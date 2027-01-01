module

public import SymPlGH.Evaluation.Odd.Record.FoldXU
public import SymPlGH.Evaluation.Odd.Record.RevFoldX

/-!
# The preorder entries of the tree of the fold, token by token

See Section 15.

The preorder entries of the tree of the fold (`jvU`) are read token by token from the flat preorder of the distributed
tree (`entriesTok`): a leaf token gives the entry of its leaf, with the values at its member of the leaf of its next
piece; a node token gives the entries of its own joins and empty leaves (`nodeEntriesU`): the empty leaf of a node
without children, the join and the empty leaf of a node with one child, the joins of the comb of a node with at least
two children, top first (`combSchU`). The coefficients of a node token depend only on the node, the dimension of the
edge above it being that of its input type. The member of a token is the member reached after the pieces of the tokens
before it. On a typed tree, when the transport along the word is defined, these are the preorder entries of the tree
of the fold (`preEntries_jvU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg DTree
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- An entry of the preorder of a tree of the fold with the key extension. -/
abbrev EntryU (K : Type) := (Bool × (NodeVal K × (ℕ × List (ℕ × ℕ)))) × JoinData K

/-- The value carried by the entries of the joins (`valX₀` of the key extension). -/
def x₀U (K : Type) : NodeVal K × (ℕ × List (ℕ × ℕ)) := (([], [], []), (0, []))

/-- **The entry of a join** with its vector scheme. -/
def joinEntryU {K : Type} (vsch : List (List (VTerm K))) : EntryU K := ((false, x₀U K), ([], (vsch, ([], 0))))

section Entries

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

variable (V) in
/-- **The entry of a leaf** at a member and an offset, for `k` vectors with coefficients `A`. -/
def leafEntryU (i : Fam.ι) (s : ℕ) (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) : EntryU L.K :=
  ((true, (V.leafVal Fam eι (Γ₀ ++ lineUnits R) i U k A, V.extU Fam eι gc i s U)), ([], ([], ([], 0))))

variable (laws) in
/-- **The vector schemes of the joins of a comb** above an accumulated left part of `kacc` vectors, for the edge types
of the remaining children, top first: the coefficients of the node at the top join, the identity below. -/
def combSchU (ν : DNode R) (d : ℕ) : List ℕ → ℕ → List (Option (Option (Fin R.letters))) →
    List (List (List (VTerm L.K)))
  | _, _, [] => []
  | dimsRev, kacc, [o] => [trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) d kacc
      (R.dEdgeDim o) fun e b₁ b₂ => R.dCoeff laws ν e (mixDecodeRev (R.dEdgeDim o :: dimsRev) (b₁ * R.dEdgeDim o + b₂))]
  | dimsRev, kacc, o :: o' :: os => combSchU ν d (R.dEdgeDim o :: dimsRev) (kacc * R.dEdgeDim o) (o' :: os) ++
      [trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg) (kacc * R.dEdgeDim o) kacc
        (R.dEdgeDim o) fun i' b₁ b₂ => if i' = b₁ * R.dEdgeDim o + b₂ then 1 else 0]

variable (V) in
/-- **The entries of a node token** at a member and an offset: the empty leaf of a node without children, the join and
the empty leaf of a node with one child, the joins of the comb of a node with at least two children, top first. -/
def nodeEntriesU (i : Fam.ι) (s : ℕ) (ν : DNode R) : List (EntryU L.K) :=
  match R.dOutputs ν with
  | [] => [V.leafEntryU Fam eι Γ₀ gc i s [] (R.dEdgeDim (R.dInput ν))
      fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q]
  | [o] => [joinEntryU (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
        (R.dEdgeDim (R.dInput ν)) 1 (R.dEdgeDim o) fun e _ b₂ => R.dCoeff laws ν e [b₂]),
      V.leafEntryU Fam eι Γ₀ gc i s [] 1 fun _ q => R.regAt R.unit q]
  | o₁ :: o₂ :: os =>
    (combSchU laws Γ₀ ν (R.dEdgeDim (R.dInput ν)) [R.dEdgeDim o₁] (R.dEdgeDim o₁) (o₂ :: os)).map joinEntryU

variable (V) in
/-- **The entries of a flat token** at a member and an offset, with the pieces of the token. -/
def tokEntriesU (i : Fam.ι) (s : ℕ) : Option (Fin R.letters) ⊕ DNode R → List (Fin V.pieces) → List (EntryU L.K)
  | .inl t, U => [V.leafEntryU Fam eι Γ₀ gc i s U (R.posDim t) idCoeff]
  | .inr ν, _ => V.nodeEntriesU Fam eι Γ₀ gc i s ν

variable (V) in
/-- **The entries of a flat preorder read token by token**: each token at the member reached after the pieces of the
tokens before it, at the offset of its pieces. -/
def entriesTok : Fam.ι → ℕ → List (Option (Fin R.letters) ⊕ DNode R) → List (Fin V.pieces) → List (EntryU L.K)
  | _, _, [], _ => []
  | i, s, tok :: F, ps => V.tokEntriesU Fam eι Γ₀ gc i s tok (ps.take (tokLetters tok)) ++
      entriesTok (nextMember Fam i (ps.take (tokLetters tok))) (s + tokLetters tok) F (ps.drop (tokLetters tok))

/-- **The member after the tokens**, token by token. -/
def memAfter : Fam.ι → List (Option (Fin R.letters) ⊕ DNode R) → List (Fin V.pieces) → Fam.ι
  | i, [], _ => i
  | i, tok :: F, ps => memAfter (nextMember Fam i (ps.take (tokLetters tok))) F (ps.drop (tokLetters tok))

/-- The token entries of `tok :: F` are those of `tok` followed by those of `F` on the remaining
positions. -/
theorem entriesTok_cons (i : Fam.ι) (s : ℕ) (tok : Option (Fin R.letters) ⊕ DNode R)
    (F : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)) :
    V.entriesTok Fam eι Γ₀ gc i s (tok :: F) ps = V.tokEntriesU Fam eι Γ₀ gc i s tok (ps.take (tokLetters tok)) ++
      V.entriesTok Fam eι Γ₀ gc (nextMember Fam i (ps.take (tokLetters tok))) (s + tokLetters tok) F
        (ps.drop (tokLetters tok)) := rfl

/-- **A node token is read at the member and the offset of the token after it.** -/
theorem entriesTok_inr (hstep : Fam.Stepwise) (i : Fam.ι) (s : ℕ) (ν : DNode R)
    (F : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)) :
    V.entriesTok Fam eι Γ₀ gc i s (Sum.inr ν :: F) ps =
      V.nodeEntriesU Fam eι Γ₀ gc i s ν ++ V.entriesTok Fam eι Γ₀ gc i s F ps := by
  change V.nodeEntriesU Fam eι Γ₀ gc i s ν ++ V.entriesTok Fam eι Γ₀ gc (nextMember Fam i []) s F ps = _
  rw [nextMember_nil Fam hstep]

/-- The token entries of a concatenation are those of the parts on the corresponding positions. -/
theorem entriesTok_append : ∀ (i : Fam.ι) (s : ℕ) (F₁ F₂ : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)),
    V.entriesTok Fam eι Γ₀ gc i s (F₁ ++ F₂) ps = V.entriesTok Fam eι Γ₀ gc i s F₁ ps ++
      V.entriesTok Fam eι Γ₀ gc (memAfter Fam i F₁ ps) (s + (F₁.map tokLetters).sum) F₂
        (ps.drop (F₁.map tokLetters).sum)
  | i, s, [], F₂, ps => by simp [entriesTok, memAfter]
  | i, s, tok :: F₁, F₂, ps => by
    rw [List.cons_append, entriesTok, entriesTok, entriesTok_append _ _ F₁ F₂, List.drop_drop, List.append_assoc]
    simp only [memAfter, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The token entries read only as many positions as their letters. -/
theorem entriesTok_take : ∀ (i : Fam.ι) (s : ℕ) (F : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)),
    V.entriesTok Fam eι Γ₀ gc i s F ps = V.entriesTok Fam eι Γ₀ gc i s F (ps.take (F.map tokLetters).sum)
  | _, _, [], _ => rfl
  | i, s, tok :: F, ps => by
    rw [entriesTok, entriesTok, entriesTok_take _ _ F (ps.drop (tokLetters tok)),
      entriesTok_take _ _ F ((ps.take ((tok :: F).map tokLetters).sum).drop (tokLetters tok))]
    simp only [List.map_cons, List.sum_cons, List.take_take, List.drop_take, Nat.add_sub_cancel_left,
      Nat.le_add_right, min_eq_left, min_self]

/-- **The member reached after a concatenation is reached in two steps** when the transport along it is defined. -/
theorem nextMember_append (hstep : Fam.Stepwise) (i : Fam.ι) (A B : List (Fin V.pieces))
    (h : (Fam.trm i (A ++ B)).isSome) : nextMember Fam (nextMember Fam i A) B = nextMember Fam i (A ++ B) := by
  have hA := trm_left_of_isSome Fam hstep i A B h
  have hB := trm_right_of_isSome Fam hstep i A B h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hB
  have hAB : Fam.trm i (A ++ B) = some k := by rw [VerFamily.trm_append hstep, hA]; exact hk
  show (Fam.trm (nextMember Fam i A) B).getD (nextMember Fam i A) = (Fam.trm i (A ++ B)).getD i
  rw [hk, hAB]
  rfl

/-- **The member after the tokens is the member reached after their pieces** when the transport is defined. -/
theorem memAfter_eq (hstep : Fam.Stepwise) : ∀ (i : Fam.ι) (F : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)), (Fam.trm i (ps.take (F.map tokLetters).sum)).isSome →
    memAfter Fam i F ps = nextMember Fam i (ps.take (F.map tokLetters).sum)
  | i, [], ps, _ => by
    simp only [memAfter, List.map_nil, List.sum_nil, List.take_zero]
    exact (nextMember_nil Fam hstep i).symm
  | i, tok :: F, ps, h => by
    have hsplit : ps.take ((tok :: F).map tokLetters).sum =
        ps.take (tokLetters tok) ++ (ps.drop (tokLetters tok)).take (F.map tokLetters).sum := by
      simp only [List.map_cons, List.sum_cons]
      exact List.take_add ..
    rw [hsplit] at h ⊢
    rw [memAfter, memAfter_eq hstep (nextMember Fam i (ps.take (tokLetters tok))) F _
      (trm_right_of_isSome Fam hstep i _ _ h), nextMember_append Fam hstep i _ _ h]

/-- For a stepwise family, a defined transition along `A ++ B` has a defined transition along `A`.
-/
theorem isSome_trm_left (hstep : Fam.Stepwise) (i : Fam.ι) (A B : List (Fin V.pieces))
    (h : (Fam.trm i (A ++ B)).isSome) : (Fam.trm i A).isSome := by
  rw [trm_left_of_isSome Fam hstep i A B h]
  rfl

variable (V) in
/-- **The preorder entries of the children of a comb** after an accumulated left part on the word `wacc`, each child at
the member reached after the word before it. -/
def combChildrenU (i : Fam.ι) (s : ℕ) : List (Fin V.pieces) → List (DTree (DNode R)) →
    List (Option (Option (Fin R.letters))) → List (Option (Fin R.letters)) → List (Fin V.pieces) → List (EntryU L.K)
  | _, [], _, _, _ => []
  | wacc, c :: cs, outs, ts, ps =>
    (V.jvU Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))).preEntries (x₀U L.K) ++
      combChildrenU i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs.tail (ts.drop c.leaves)
        (ps.drop (countSome (ts.take c.leaves)))

/-- **The preorder entries of a comb**: the joins of the comb, top first, the entries of the accumulated left part, and
those of the remaining children. -/
theorem preEntries_combJvU (i : Fam.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    outs.length = cs.length →
    (V.combJvU Fam eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).preEntries (x₀U L.K) =
      (combSchU laws Γ₀ ν d dimsRev kacc outs).map joinEntryU ++ acc.preEntries (x₀U L.K) ++
        V.combChildrenU Fam eι Γ₀ gc i s wacc cs outs ts ps
  | [], _, acc, _, _, outs, _, _, h => by
    obtain rfl : outs = [] := List.length_eq_zero_iff.mp h
    simp [combJvU, combSchU, combChildrenU]
  | [c], dimsRev, acc, kacc, wacc, outs, ts, ps, h => by
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := List.length_eq_one_iff.mp h
    simp [combJvU, combSchU, combChildrenU, JVTreeX.preEntries, joinEntryU]
  | c :: c' :: cs, dimsRev, acc, kacc, wacc, outs, ts, ps, h => by
    match outs, h with
    | [], h => simp at h
    | [_], h => simp at h
    | o :: o' :: os, h =>
      have hos : (o' :: os).length = (c' :: cs).length := by simpa using h
      rw [combJvU]
      simp only [List.headD_cons, List.tail_cons]
      rw [preEntries_combJvU i s ν d (c' :: cs) _ _ _ _ _ _ _ hos]
      simp [combSchU, combChildrenU, JVTreeX.preEntries, joinEntryU]
      rfl

/-- Splitting the leaf types of a concatenated tree list splits the slots. -/
theorem leafTypes_split {A : DAlphabet L.K} (X Y : List A.edge) (ts : List (Option (Fin R.letters)))
    (f : Option (Fin R.letters) → A.edge) (n : ℕ) (hX : X.length = n) (h : X ++ Y = ts.map f) :
    X = (ts.take n).map f ∧ Y = (ts.drop n).map f := by
  constructor
  · rw [List.map_take, ← h, List.take_left' hX]
  · rw [List.map_drop, ← h, List.drop_left' hX]

mutual
/-- **The preorder entries of the tree of the fold are read token by token** (Section 15): on a
well-formed typed tree, at the dimension of the type of its root edge, when the transport along the word is defined. -/
theorem preEntries_jvU (hstep : Fam.Stepwise) : ∀ (i : Fam.ι) (s : ℕ) (t : Option (Option (Fin R.letters)))
    (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    WF (R.distAlphabet laws) T → Typed (R.distAlphabet laws) t T →
    leafTypes (R.distAlphabet laws) t T = ts.map some → ts.length = T.leaves → ps.length = countSome ts →
    (Fam.trm i ps).isSome →
    (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim t) T ts ps).preEntries (x₀U L.K) =
      V.entriesTok Fam eι Γ₀ gc i s (flatOf T ts) ps
  | i, s, t, .leaf, ts, ps, _, _, hty, hts, _, _ => by
    obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := List.length_eq_one_iff.mp (by simpa [leaves] using hts)
    obtain rfl : t = some t' := by simpa [leafTypes] using hty
    cases t' <;> rfl
  | i, s, t, .node ν [], ts, ps, hw, hty, _, hts, _, _ => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.mp (by simpa [leaves, leavesL] using hts)
    have hk : R.dOutputs ν = [] := List.length_eq_zero_iff.mp (by simpa using hw.1)
    have hin : R.dInput ν = t := hty.1
    simp only [jvU, flatOf, flatOfL, entriesTok, tokEntriesU, nodeEntriesU, hk, hin, JVTreeX.preEntries,
      leafEntryU, List.append_nil]
  | i, s, t, .node ν [c], ts, ps, hw, hty, hlt, hts, hps, halive => by
    obtain ⟨o, ho⟩ : ∃ o, R.dOutputs ν = [o] := List.length_eq_one_iff.mp (by simpa using hw.1)
    have hin : R.dInput ν = t := hty.1
    have hty2 : TypedL (R.distAlphabet laws) [o] [c] := by
      have h := hty.2
      rw [show (R.distAlphabet laws).outputs ν = [o] from ho] at h
      exact h
    have hlt2 : leafTypesL (R.distAlphabet laws) [o] [c] = ts.map some := by
      have h : leafTypesL (R.distAlphabet laws) ((R.distAlphabet laws).outputs ν) [c] = ts.map some := hlt
      rw [show (R.distAlphabet laws).outputs ν = [o] from ho] at h
      exact h
    have hlc : ts.length = c.leaves := by simpa [leaves, leavesL] using hts
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    have hpk : ps.take (countSome ts) = ps := List.take_of_length_le (by omega)
    have IH := preEntries_jvU hstep i s o c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) hw.2.1
      hty2.1 (by rw [htk]; simpa [leafTypesL] using hlt2) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
      (by rw [htk, hpk]; exact halive)
    rw [htk, hpk] at IH
    rw [show flatOf (.node ν [c]) ts = Sum.inr ν :: (flatOf c (ts.take c.leaves) ++ []) from rfl,
      entriesTok_inr Fam eι Γ₀ gc hstep, List.append_nil, htk, ← IH]
    simp only [jvU, ho, List.headD_cons, JVTreeX.preEntries, nodeEntriesU, hin, joinEntryU, leafEntryU,
      List.cons_append, List.nil_append, htk, hpk]
  | i, s, t, .node ν (c₁ :: c₂ :: cs), ts, ps, hw, hty, hlt, hts, hps, halive => by
    have hlen : (R.dOutputs ν).length = cs.length + 2 := by simpa using hw.1
    obtain ⟨o₁, o₂, os, ho⟩ : ∃ o₁ o₂ os, R.dOutputs ν = o₁ :: o₂ :: os := by
      match h : R.dOutputs ν with
      | [] => rw [h] at hlen; simp at hlen
      | [_] => rw [h] at hlen; simp at hlen
      | o₁ :: o₂ :: os => exact ⟨o₁, o₂, os, rfl⟩
    have hos : (o₂ :: os).length = (c₂ :: cs).length := by
      rw [ho] at hlen
      simpa using hlen
    have hin : R.dInput ν = t := hty.1
    have hty2 : TypedL (R.distAlphabet laws) (o₁ :: o₂ :: os) (c₁ :: c₂ :: cs) := by
      have h := hty.2
      rw [show (R.distAlphabet laws).outputs ν = o₁ :: o₂ :: os from ho] at h
      exact h
    have hlt2 : leafTypes (R.distAlphabet laws) o₁ c₁ ++ leafTypesL (R.distAlphabet laws) (o₂ :: os) (c₂ :: cs) =
        ts.map some := by
      have h : leafTypesL (R.distAlphabet laws) ((R.distAlphabet laws).outputs ν) (c₁ :: c₂ :: cs) = ts.map some := hlt
      rw [show (R.distAlphabet laws).outputs ν = o₁ :: o₂ :: os from ho] at h
      exact h
    have hw₁ : WF (R.distAlphabet laws) c₁ := hw.2.1
    have hwL : WFL (R.distAlphabet laws) (c₂ :: cs) := hw.2.2
    have hl1 := length_leafTypes (R.distAlphabet laws) o₁ c₁ hw₁
    obtain ⟨hlt₁, hltL⟩ := leafTypes_split _ _ ts some c₁.leaves hl1 hlt2
    have hlsum : ts.length = c₁.leaves + leavesL (c₂ :: cs) := by simpa [leaves, leavesL] using hts
    have hsplit := countSome_take_add_drop ts c₁.leaves
    have htl₁ : (ts.take c₁.leaves).length = c₁.leaves := by simp; omega
    have hpl₁ : (ps.take (countSome (ts.take c₁.leaves))).length = countSome (ts.take c₁.leaves) := by
      simp; omega
    have halive₁ : (Fam.trm i (ps.take (countSome (ts.take c₁.leaves)))).isSome :=
      isSome_trm_left Fam hstep i _ (ps.drop (countSome (ts.take c₁.leaves)))
        (by rw [List.take_append_drop]; exact halive)
    have IH₁ := preEntries_jvU hstep i s o₁ c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))) hw₁
      hty2.1 hlt₁ htl₁ hpl₁ halive₁
    have hch := combChildrenU_eq hstep i s (ps.take (countSome (ts.take c₁.leaves))) (c₂ :: cs) (o₂ :: os)
      (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves))) hwL hty2.2 hos hltL
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (by rw [List.take_append_drop]; exact halive)
    have hcomb := preEntries_combJvU Fam eι Γ₀ gc i s ν (R.dEdgeDim t) (c₂ :: cs) [R.dEdgeDim o₁]
      (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim o₁) c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim o₁) (ps.take (countSome (ts.take c₁.leaves))) (o₂ :: os) (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) hos
    have hjv : V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim t) (.node ν (c₁ :: c₂ :: cs)) ts ps =
        V.combJvU Fam eι Γ₀ gc i s ν (R.dEdgeDim t) [R.dEdgeDim o₁]
          (V.jvU Fam eι Γ₀ gc i s (R.dEdgeDim o₁) c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
          (R.dEdgeDim o₁) (ps.take (countSome (ts.take c₁.leaves))) (c₂ :: cs) (o₂ :: os) (ts.drop c₁.leaves)
          (ps.drop (countSome (ts.take c₁.leaves))) := by
      rw [jvU, ho]
      rfl
    have hL := letters_flatOf c₁ (ts.take c₁.leaves) htl₁
    have hmem := memAfter_eq Fam hstep i (flatOf c₁ (ts.take c₁.leaves)) ps (by rw [hL]; exact halive₁)
    have htake := entriesTok_take Fam eι Γ₀ gc i s (flatOf c₁ (ts.take c₁.leaves)) ps
    rw [hjv, hcomb, hch, IH₁]
    rw [show flatOf (.node ν (c₁ :: c₂ :: cs)) ts = Sum.inr ν :: (flatOf c₁ (ts.take c₁.leaves) ++
      flatOfL (c₂ :: cs) (ts.drop c₁.leaves)) from rfl, entriesTok_inr Fam eι Γ₀ gc hstep,
      entriesTok_append Fam eι Γ₀ gc i s (flatOf c₁ (ts.take c₁.leaves)), htake, hmem, hL, hpl₁]
    simp only [nodeEntriesU, ho, hin, List.append_assoc]
/-- **The preorder entries of the children of a comb are read token by token.** -/
theorem combChildrenU_eq (hstep : Fam.Stepwise) : ∀ (i : Fam.ι) (s : ℕ) (wacc : List (Fin V.pieces))
    (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    WFL (R.distAlphabet laws) cs → TypedL (R.distAlphabet laws) outs cs → outs.length = cs.length →
    leafTypesL (R.distAlphabet laws) outs cs = ts.map some → ts.length = leavesL cs → ps.length = countSome ts →
    (Fam.trm i (wacc ++ ps)).isSome →
    V.combChildrenU Fam eι Γ₀ gc i s wacc cs outs ts ps =
      V.entriesTok Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length) (flatOfL cs ts) ps
  | _, _, _, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | i, s, wacc, c :: cs, outs, ts, ps, hw, hty, hlen, hlt, hts, hps, halive => by
    cases outs with
    | nil => simp at hlen
    | cons o outs' =>
      have hty' : Typed (R.distAlphabet laws) o c ∧ TypedL (R.distAlphabet laws) outs' cs := hty
      have hlt' : leafTypes (R.distAlphabet laws) o c ++ leafTypesL (R.distAlphabet laws) outs' cs = ts.map some :=
        hlt
      have hl1 := length_leafTypes (R.distAlphabet laws) o c hw.1
      obtain ⟨hlt₁, hltL⟩ := leafTypes_split _ _ ts some c.leaves hl1 hlt'
      have hlsum : ts.length = c.leaves + leavesL cs := by simpa [leavesL] using hts
      have hsplit := countSome_take_add_drop ts c.leaves
      have htl₁ : (ts.take c.leaves).length = c.leaves := by simp; omega
      have hpl₁ : (ps.take (countSome (ts.take c.leaves))).length = countSome (ts.take c.leaves) := by
        simp; omega
      have halive' : (Fam.trm i (wacc ++ ps.take (countSome (ts.take c.leaves)))).isSome :=
        isSome_trm_left Fam hstep i _ (ps.drop (countSome (ts.take c.leaves)))
          (by rw [List.append_assoc, List.take_append_drop]; exact halive)
      have halive₁ := trm_right_of_isSome Fam hstep i wacc _ halive'
      have IH₁ := preEntries_jvU hstep (nextMember Fam i wacc) (s + wacc.length) o c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))) hw.1 hty'.1 hlt₁ htl₁ hpl₁ halive₁
      have IH₂ := combChildrenU_eq hstep i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs'
        (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) hw.2 hty'.2 (by simpa using hlen) hltL
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (by rw [List.append_assoc, List.take_append_drop]; exact halive)
      have hL := letters_flatOf c (ts.take c.leaves) htl₁
      have hmem := memAfter_eq Fam hstep (nextMember Fam i wacc) (flatOf c (ts.take c.leaves)) ps
        (by rw [hL]; exact halive₁)
      have htake := entriesTok_take Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length)
        (flatOf c (ts.take c.leaves)) ps
      rw [show V.combChildrenU Fam eι Γ₀ gc i s wacc (c :: cs) (o :: outs') ts ps =
          (V.jvU Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length) (R.dEdgeDim o) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).preEntries (x₀U L.K) ++
          V.combChildrenU Fam eι Γ₀ gc i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs'
            (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) from rfl, IH₁, IH₂,
        show flatOfL (c :: cs) ts = flatOf c (ts.take c.leaves) ++ flatOfL cs (ts.drop c.leaves) from rfl,
        entriesTok_append Fam eι Γ₀ gc (nextMember Fam i wacc) (s + wacc.length) (flatOf c (ts.take c.leaves)), htake,
        hmem, hL, nextMember_append Fam hstep i _ _ halive', List.length_append, hpl₁, Nat.add_assoc]
end

end Entries

end VerificationData

end SymPlGH.Evaluation.Odd.Record
