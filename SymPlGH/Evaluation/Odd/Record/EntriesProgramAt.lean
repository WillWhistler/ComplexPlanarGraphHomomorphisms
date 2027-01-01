module

public import SymPlGH.Evaluation.Odd.Record.FoldXAt
public import SymPlGH.Evaluation.Odd.Record.EntriesProgram

/-!
# The preorder entries of the tree of the fold at the members of a family, token by token, and their program

See Section 15.

The preorder entries of the tree of the fold (`PhaseWire.jvU`) are read token by token from the flat preorder of the
distributed tree (`PhaseWire.entriesTok`): a leaf token gives the entry of its leaf, with the values at its member of
the leaf of its next piece; a node token gives the entries of its own joins and empty leaves
(`PhaseWire.nodeEntriesAt`). The member of a token is the member reached after the pieces of the tokens before it. On
a typed tree, when the transport along the word is defined, these are the preorder entries of the tree of the fold
(`PhaseWire.preEntries_jvU`).

With the members numbered by `ι ≃ Fin M`, the entries are read from the table of each node code at the member code
reached along the pieces before it (`PhaseWire.progEntriesAt`, with the member codes `PhaseFamily.memFold`), and this
is the token reading when the transport is defined (`PhaseWire.progEntriesAt_eq`). The program of the entries
(`PhaseWire.entriesProgramAt`) computes them (`PhaseWire.entriesProgramAt_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg DTree
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerificationData (idCoeff codesAt EntryU x₀U joinEntryU combSchU coeffRows length_coeffRows rowsCoeff
  rowsCoeff_coeffRows rowsCoeff_coeffRows_id ItemU nodeTemplateU pTemplateU pLetters_physTok codesAt_take zip_take'
  zip_drop' codesAt_drop leafTypes_split vtermsBits itemBits entryCtxBits entryUBits finiteFunctionProgram_run_eq_fun)
open VerShared (VTrack)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)
  {M : ℕ} (eι : F.ι ≃ Fin M) (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (gc : ℕ → ℕ)

/-! ## The entries token by token -/

/-- **The entry of a leaf** at a member and an offset, for `k` vectors with coefficients `cf`. -/
def leafEntryAt (i : F.ι) (s : ℕ) (U : List (Fin V.pieces)) (k : ℕ) (cf : ℕ → ℕ → L.K) : EntryU L.K :=
  ((true, (Wa.leafValAt F (Γ₀ ++ lineUnits R) i U k cf, extAt F eι gc i s U)), ([], ([], ([], 0))))

/-- **The entries of a node token** at a member and an offset: the empty leaf of a node without children, the join and
the empty leaf of a node with one child, the joins of the comb of a node with at least two children, top first. -/
def nodeEntriesAt (i : F.ι) (s : ℕ) (ν : DNode R) : List (EntryU L.K) :=
  match R.dOutputs ν with
  | [] => [Wa.leafEntryAt F eι Γ₀ gc i s [] (R.dEdgeDim (R.dInput ν))
      fun e q => R.dCoeff laws ν e [] * R.regAt R.unit q]
  | [o] => [joinEntryU (trackScheme (Γ₀ ++ lineUnits R).length Γ₀.length (Fintype.card R.Reg)
        (R.dEdgeDim (R.dInput ν)) 1 (R.dEdgeDim o) fun e _ b₂ => R.dCoeff laws ν e [b₂]),
      Wa.leafEntryAt F eι Γ₀ gc i s [] 1 fun _ q => R.regAt R.unit q]
  | o₁ :: o₂ :: os =>
    (combSchU laws Γ₀ ν (R.dEdgeDim (R.dInput ν)) [R.dEdgeDim o₁] (R.dEdgeDim o₁) (o₂ :: os)).map joinEntryU

/-- **The entries of a flat token** at a member and an offset, with the pieces of the token. -/
def tokEntriesAt (i : F.ι) (s : ℕ) : Option (Fin R.letters) ⊕ DNode R → List (Fin V.pieces) → List (EntryU L.K)
  | .inl t, U => [Wa.leafEntryAt F eι Γ₀ gc i s U (R.posDim t) idCoeff]
  | .inr ν, _ => Wa.nodeEntriesAt F eι Γ₀ gc i s ν

/-- **The entries of a flat preorder read token by token**: each token at the member reached after the pieces of the
tokens before it, at the offset of its pieces. -/
def entriesTok : F.ι → ℕ → List (Option (Fin R.letters) ⊕ DNode R) → List (Fin V.pieces) → List (EntryU L.K)
  | _, _, [], _ => []
  | i, s, tok :: T, ps => Wa.tokEntriesAt F eι Γ₀ gc i s tok (ps.take (tokLetters tok)) ++
      entriesTok (F.nextMember i (ps.take (tokLetters tok))) (s + tokLetters tok) T (ps.drop (tokLetters tok))

/-- **The member after the tokens**, token by token. -/
def memAfter : F.ι → List (Option (Fin R.letters) ⊕ DNode R) → List (Fin V.pieces) → F.ι
  | i, [], _ => i
  | i, tok :: T, ps => memAfter (F.nextMember i (ps.take (tokLetters tok))) T (ps.drop (tokLetters tok))

variable {Wa F eι Γ₀ gc}

/-- The entries of a token list headed by `tok` are the entries of `tok` followed by those of the tail, at the member
reached after `tok`. -/
theorem entriesTok_cons (i : F.ι) (s : ℕ) (tok : Option (Fin R.letters) ⊕ DNode R)
    (T : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)) :
    Wa.entriesTok F eι Γ₀ gc i s (tok :: T) ps = Wa.tokEntriesAt F eι Γ₀ gc i s tok (ps.take (tokLetters tok)) ++
      Wa.entriesTok F eι Γ₀ gc (F.nextMember i (ps.take (tokLetters tok))) (s + tokLetters tok) T
        (ps.drop (tokLetters tok)) := rfl

/-- **A node token is read at the member and the offset of the token after it.** -/
theorem entriesTok_inr (hF : F.Laws) (i : F.ι) (s : ℕ) (ν : DNode R)
    (T : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)) :
    Wa.entriesTok F eι Γ₀ gc i s (Sum.inr ν :: T) ps =
      Wa.nodeEntriesAt F eι Γ₀ gc i s ν ++ Wa.entriesTok F eι Γ₀ gc i s T ps := by
  change Wa.nodeEntriesAt F eι Γ₀ gc i s ν ++ Wa.entriesTok F eι Γ₀ gc (F.nextMember i []) s T ps = _
  rw [PhaseFamily.nextMember_nil hF]

/-- The entries of a concatenation of token lists are the entries of the first list followed by those of the second,
read from the member reached after the first. -/
theorem entriesTok_append : ∀ (i : F.ι) (s : ℕ) (T₁ T₂ : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)),
    Wa.entriesTok F eι Γ₀ gc i s (T₁ ++ T₂) ps = Wa.entriesTok F eι Γ₀ gc i s T₁ ps ++
      Wa.entriesTok F eι Γ₀ gc (memAfter F i T₁ ps) (s + (T₁.map tokLetters).sum) T₂
        (ps.drop (T₁.map tokLetters).sum)
  | i, s, [], T₂, ps => by simp [entriesTok, memAfter]
  | i, s, tok :: T₁, T₂, ps => by
    rw [List.cons_append, entriesTok, entriesTok, entriesTok_append _ _ T₁ T₂, List.drop_drop, List.append_assoc]
    simp only [memAfter, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The entries of a token list `T` depend only on the first `(T.map tokLetters).sum` pieces. -/
theorem entriesTok_take : ∀ (i : F.ι) (s : ℕ) (T : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)),
    Wa.entriesTok F eι Γ₀ gc i s T ps = Wa.entriesTok F eι Γ₀ gc i s T (ps.take (T.map tokLetters).sum)
  | _, _, [], _ => rfl
  | i, s, tok :: T, ps => by
    rw [entriesTok, entriesTok, entriesTok_take _ _ T (ps.drop (tokLetters tok)),
      entriesTok_take _ _ T ((ps.take ((tok :: T).map tokLetters).sum).drop (tokLetters tok))]
    simp only [List.map_cons, List.sum_cons, List.take_take, List.drop_take, Nat.add_sub_cancel_left,
      Nat.le_add_right, min_eq_left, min_self]

/-- **The member after the tokens is the member reached after their pieces** when the transport is defined. -/
theorem memAfter_eq (hF : F.Laws) : ∀ (i : F.ι) (T : List (Option (Fin R.letters) ⊕ DNode R))
    (ps : List (Fin V.pieces)), (F.trm i (ps.take (T.map tokLetters).sum)).isSome →
    memAfter F i T ps = F.nextMember i (ps.take (T.map tokLetters).sum)
  | i, [], ps, _ => by
    simp only [memAfter, List.map_nil, List.sum_nil, List.take_zero]
    exact (PhaseFamily.nextMember_nil hF i).symm
  | i, tok :: T, ps, h => by
    have hsplit : ps.take ((tok :: T).map tokLetters).sum =
        ps.take (tokLetters tok) ++ (ps.drop (tokLetters tok)).take (T.map tokLetters).sum := by
      simp only [List.map_cons, List.sum_cons]
      exact List.take_add ..
    rw [hsplit] at h ⊢
    rw [memAfter, memAfter_eq hF (F.nextMember i (ps.take (tokLetters tok))) T _
      (PhaseFamily.trm_right_of_isSome hF i _ _ h), PhaseFamily.nextMember_append hF i _ _ h]

/-- If the member of a family is defined after `P ++ Q`, it is defined after `P`. -/
theorem isSome_trm_left (hF : F.Laws) (i : F.ι) (P Q : List (Fin V.pieces)) (h : (F.trm i (P ++ Q)).isSome) :
    (F.trm i P).isSome := by
  rw [PhaseFamily.trm_left_of_isSome hF i P Q h]
  rfl

variable (Wa F eι Γ₀ gc)

/-- **The preorder entries of the children of a comb** after an accumulated left part on the word `wacc`, each child at
the member reached after the word before it. -/
def combChildrenAt (i : F.ι) (s : ℕ) : List (Fin V.pieces) → List (DTree (DNode R)) →
    List (Option (Option (Fin R.letters))) → List (Option (Fin R.letters)) → List (Fin V.pieces) → List (EntryU L.K)
  | _, [], _, _, _ => []
  | wacc, c :: cs, outs, ts, ps =>
    (Wa.jvU F eι Γ₀ gc (F.nextMember i wacc) (s + wacc.length) (R.dEdgeDim (outs.headD none)) c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves)))).preEntries (x₀U L.K) ++
      combChildrenAt i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs.tail (ts.drop c.leaves)
        (ps.drop (countSome (ts.take c.leaves)))

variable {Wa F eι Γ₀ gc}

/-- **The preorder entries of a comb**: the joins of the comb, top first, the entries of the accumulated left part, and
those of the remaining children. -/
theorem preEntries_combJvU (i : F.ι) (s : ℕ) (ν : DNode R) (d : ℕ) : ∀ (cs : List (DTree (DNode R)))
    (dimsRev : List ℕ) (acc : JVTreeX L.K (ℕ × List (ℕ × ℕ))) (kacc : ℕ) (wacc : List (Fin V.pieces))
    (outs : List (Option (Option (Fin R.letters)))) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    outs.length = cs.length →
    (Wa.combJvU F eι Γ₀ gc i s ν d dimsRev acc kacc wacc cs outs ts ps).preEntries (x₀U L.K) =
      (combSchU laws Γ₀ ν d dimsRev kacc outs).map joinEntryU ++ acc.preEntries (x₀U L.K) ++
        Wa.combChildrenAt F eι Γ₀ gc i s wacc cs outs ts ps
  | [], _, acc, _, _, outs, _, _, h => by
    obtain rfl : outs = [] := List.length_eq_zero_iff.mp h
    simp [combJvU, combSchU, combChildrenAt]
  | [c], dimsRev, acc, kacc, wacc, outs, ts, ps, h => by
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := List.length_eq_one_iff.mp h
    simp [combJvU, combSchU, combChildrenAt, JVTreeX.preEntries, joinEntryU]
  | c :: c' :: cs, dimsRev, acc, kacc, wacc, outs, ts, ps, h => by
    match outs, h with
    | [], h => simp at h
    | [_], h => simp at h
    | o :: o' :: os, h =>
      have hos : (o' :: os).length = (c' :: cs).length := by simpa using h
      rw [combJvU]
      simp only [List.headD_cons, List.tail_cons]
      rw [preEntries_combJvU i s ν d (c' :: cs) _ _ _ _ _ _ _ hos]
      simp [combSchU, combChildrenAt, JVTreeX.preEntries, joinEntryU]
      rfl

mutual
/-- **The preorder entries of the tree of the fold are read token by token** (Section 15): on a
well-formed typed tree, at the dimension of the type of its root edge, when the transport along the word is defined. -/
theorem preEntries_jvU (hF : F.Laws) : ∀ (i : F.ι) (s : ℕ) (t : Option (Option (Fin R.letters)))
    (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    WF (R.distAlphabet laws) T → Typed (R.distAlphabet laws) t T →
    leafTypes (R.distAlphabet laws) t T = ts.map some → ts.length = T.leaves → ps.length = countSome ts →
    (F.trm i ps).isSome →
    (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim t) T ts ps).preEntries (x₀U L.K) =
      Wa.entriesTok F eι Γ₀ gc i s (flatOf T ts) ps
  | i, s, t, .leaf, ts, ps, _, _, hty, hts, _, _ => by
    obtain ⟨t', rfl⟩ : ∃ t', ts = [t'] := List.length_eq_one_iff.mp (by simpa [leaves] using hts)
    obtain rfl : t = some t' := by simpa [leafTypes] using hty
    cases t' <;> rfl
  | i, s, t, .node ν [], ts, ps, hw, hty, _, hts, _, _ => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.mp (by simpa [leaves, leavesL] using hts)
    have hk : R.dOutputs ν = [] := List.length_eq_zero_iff.mp (by simpa using hw.1)
    have hin : R.dInput ν = t := hty.1
    simp only [jvU, flatOf, flatOfL, entriesTok, tokEntriesAt, nodeEntriesAt, hk, hin, JVTreeX.preEntries,
      leafEntryAt, List.append_nil]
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
    have IH := preEntries_jvU hF i s o c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) hw.2.1
      hty2.1 (by rw [htk]; simpa [leafTypesL] using hlt2) (by rw [htk]; exact hlc) (by rw [htk, hpk]; exact hps)
      (by rw [htk, hpk]; exact halive)
    rw [htk, hpk] at IH
    rw [show flatOf (.node ν [c]) ts = Sum.inr ν :: (flatOf c (ts.take c.leaves) ++ []) from rfl,
      entriesTok_inr hF, List.append_nil, htk, ← IH]
    simp only [jvU, ho, List.headD_cons, JVTreeX.preEntries, nodeEntriesAt, hin, joinEntryU, leafEntryAt,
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
    have halive₁ : (F.trm i (ps.take (countSome (ts.take c₁.leaves)))).isSome :=
      isSome_trm_left hF i _ (ps.drop (countSome (ts.take c₁.leaves)))
        (by rw [List.take_append_drop]; exact halive)
    have IH₁ := preEntries_jvU hF i s o₁ c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))) hw₁
      hty2.1 hlt₁ htl₁ hpl₁ halive₁
    have hch := combChildrenAt_eq hF i s (ps.take (countSome (ts.take c₁.leaves))) (c₂ :: cs) (o₂ :: os)
      (ts.drop c₁.leaves) (ps.drop (countSome (ts.take c₁.leaves))) hwL hty2.2 hos hltL
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (by rw [List.take_append_drop]; exact halive)
    have hcomb := preEntries_combJvU (Wa := Wa) (F := F) (eι := eι) (Γ₀ := Γ₀) (gc := gc) i s ν (R.dEdgeDim t)
      (c₂ :: cs) [R.dEdgeDim o₁]
      (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim o₁) c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
      (R.dEdgeDim o₁) (ps.take (countSome (ts.take c₁.leaves))) (o₂ :: os) (ts.drop c₁.leaves)
      (ps.drop (countSome (ts.take c₁.leaves))) hos
    have hjv : Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim t) (.node ν (c₁ :: c₂ :: cs)) ts ps =
        Wa.combJvU F eι Γ₀ gc i s ν (R.dEdgeDim t) [R.dEdgeDim o₁]
          (Wa.jvU F eι Γ₀ gc i s (R.dEdgeDim o₁) c₁ (ts.take c₁.leaves) (ps.take (countSome (ts.take c₁.leaves))))
          (R.dEdgeDim o₁) (ps.take (countSome (ts.take c₁.leaves))) (c₂ :: cs) (o₂ :: os) (ts.drop c₁.leaves)
          (ps.drop (countSome (ts.take c₁.leaves))) := by
      rw [jvU, ho]
      rfl
    have hL := letters_flatOf c₁ (ts.take c₁.leaves) htl₁
    have hmem := memAfter_eq hF i (flatOf c₁ (ts.take c₁.leaves)) ps (by rw [hL]; exact halive₁)
    have htake := entriesTok_take (Wa := Wa) (F := F) (eι := eι) (Γ₀ := Γ₀) (gc := gc) i s
      (flatOf c₁ (ts.take c₁.leaves)) ps
    rw [hjv, hcomb, hch, IH₁]
    rw [show flatOf (.node ν (c₁ :: c₂ :: cs)) ts = Sum.inr ν :: (flatOf c₁ (ts.take c₁.leaves) ++
      flatOfL (c₂ :: cs) (ts.drop c₁.leaves)) from rfl, entriesTok_inr hF,
      entriesTok_append i s (flatOf c₁ (ts.take c₁.leaves)), htake, hmem, hL, hpl₁]
    simp only [nodeEntriesAt, ho, hin, List.append_assoc]
/-- **The preorder entries of the children of a comb are read token by token.** -/
theorem combChildrenAt_eq (hF : F.Laws) : ∀ (i : F.ι) (s : ℕ) (wacc : List (Fin V.pieces))
    (cs : List (DTree (DNode R))) (outs : List (Option (Option (Fin R.letters))))
    (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
    WFL (R.distAlphabet laws) cs → TypedL (R.distAlphabet laws) outs cs → outs.length = cs.length →
    leafTypesL (R.distAlphabet laws) outs cs = ts.map some → ts.length = leavesL cs → ps.length = countSome ts →
    (F.trm i (wacc ++ ps)).isSome →
    Wa.combChildrenAt F eι Γ₀ gc i s wacc cs outs ts ps =
      Wa.entriesTok F eι Γ₀ gc (F.nextMember i wacc) (s + wacc.length) (flatOfL cs ts) ps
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
      have halive' : (F.trm i (wacc ++ ps.take (countSome (ts.take c.leaves)))).isSome :=
        isSome_trm_left hF i _ (ps.drop (countSome (ts.take c.leaves)))
          (by rw [List.append_assoc, List.take_append_drop]; exact halive)
      have halive₁ := PhaseFamily.trm_right_of_isSome hF i wacc _ halive'
      have IH₁ := preEntries_jvU hF (F.nextMember i wacc) (s + wacc.length) o c (ts.take c.leaves)
        (ps.take (countSome (ts.take c.leaves))) hw.1 hty'.1 hlt₁ htl₁ hpl₁ halive₁
      have IH₂ := combChildrenAt_eq hF i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs'
        (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) hw.2 hty'.2 (by simpa using hlen) hltL
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (by rw [List.append_assoc, List.take_append_drop]; exact halive)
      have hL := letters_flatOf c (ts.take c.leaves) htl₁
      have hmem := memAfter_eq hF (F.nextMember i wacc) (flatOf c (ts.take c.leaves)) ps
        (by rw [hL]; exact halive₁)
      have htake := entriesTok_take (Wa := Wa) (F := F) (eι := eι) (Γ₀ := Γ₀) (gc := gc) (F.nextMember i wacc)
        (s + wacc.length) (flatOf c (ts.take c.leaves)) ps
      rw [show Wa.combChildrenAt F eι Γ₀ gc i s wacc (c :: cs) (o :: outs') ts ps =
          (Wa.jvU F eι Γ₀ gc (F.nextMember i wacc) (s + wacc.length) (R.dEdgeDim o) c (ts.take c.leaves)
            (ps.take (countSome (ts.take c.leaves)))).preEntries (x₀U L.K) ++
          Wa.combChildrenAt F eι Γ₀ gc i s (wacc ++ ps.take (countSome (ts.take c.leaves))) cs outs'
            (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves))) from rfl, IH₁, IH₂,
        show flatOfL (c :: cs) ts = flatOf c (ts.take c.leaves) ++ flatOfL cs (ts.drop c.leaves) from rfl,
        entriesTok_append (F.nextMember i wacc) (s + wacc.length) (flatOf c (ts.take c.leaves)), htake,
        hmem, hL, PhaseFamily.nextMember_append hF i _ _ halive', List.length_append, hpl₁, Nat.add_assoc]
end

/-! ## The tables of the node codes -/

/-- **The values of a leaf depend only on the coefficients of its vectors at the codes of its position.** -/
theorem leafValAt_congr (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)) (i : F.ι) (U : List (Fin V.pieces))
    (k : ℕ) {cf cf' : ℕ → ℕ → L.K} (h : ∀ e < k, ∀ q < V.posDimU U, cf e q = cf' e q) :
    Wa.leafValAt F Γ i U k cf = Wa.leafValAt F Γ i U k cf' := by
  have hv : (VTrack.leaf (V := V) U k cf).vops Γ = (VTrack.leaf (V := V) U k cf').vops Γ := by
    show (Γ.flatMap fun G => List.ofFn fun b : Fin k =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U cf b) =
      Γ.flatMap fun G => List.ofFn fun b : Fin k =>
        R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U cf' b
    congr 1
    funext G
    congr 1
    funext b
    congr 1
    unfold VerShared.leafVecs
    exact Finset.sum_congr rfl fun q hq => by rw [h b b.isLt q (Finset.mem_range.mp hq)]
  unfold leafValAt
  rw [hv]

variable (Wa F eι Γ₀)

/-- **The entry of an item of a table** at a member code and the pairs of pieces and class codes of the token. -/
def itemEntryAt (m : ℕ) (chunk : List (ℕ × ℕ)) (it : ItemU L.K) : EntryU L.K :=
  if it.1 then ((true, ((leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).run ((chunk.map Prod.fst, m), it.2.1),
      (m, chunk))), ([], ([], ([], 0))))
  else joinEntryU it.2.2

variable {Wa F eι Γ₀}

/-- For a word `U` of at most one piece, the item entry of a leaf item with coefficient rows
    `coeffRows k n cf` is the leaf entry of `U` with coefficients `cf`. -/
theorem itemEntryAt_leaf (i : F.ι) (s : ℕ) (U : List (Fin V.pieces)) (hU : U.length ≤ 1) (k n : ℕ)
    (cf : ℕ → ℕ → L.K) (hcf : ∀ e < k, ∀ q < V.posDimU U, rowsCoeff (coeffRows k n cf) e q = cf e q) :
    itemEntryAt Wa F eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length)) (true, (coeffRows k n cf, [])) =
      Wa.leafEntryAt F eι Γ₀ gc i s U k cf := by
  have hfst : ((U.map Fin.val).zip (codesAt gc s U.length)).map Prod.fst = U.map Fin.val :=
    List.map_fst_zip (by simp [codesAt])
  have hrun := leafProgramAt_run eι (Γ₀ ++ lineUnits R) i hU (coeffRows k n cf) (Wa := Wa) (F := F)
  rw [length_coeffRows] at hrun
  unfold itemEntryAt leafEntryAt
  rw [ite_eq_left rfl, hfst, hrun, leafValAt_congr (Γ₀ ++ lineUnits R) i U k hcf]
  rfl

/-- The item entry of a join item with vector terms `v` is the join entry of `v`. -/
theorem itemEntryAt_join (m : ℕ) (chunk : List (ℕ × ℕ)) (v : List (List (VTerm L.K))) :
    itemEntryAt Wa F eι Γ₀ m chunk (false, ([], v)) = joinEntryU v := by
  unfold itemEntryAt
  rw [ite_eq_right Bool.false_ne_true]

/-- **The table of a token gives the entries of the token** (Section 15): at the code of a member, the pieces of the
token and their class codes. -/
theorem template_entriesAt (i : F.ι) (s : ℕ) (b : Bool) (tk : Option (Fin R.letters) ⊕ DNode R)
    (U : List (Fin V.pieces)) (hU : U.length = tokLetters tk) :
    (pTemplateU laws Γ₀ (R.physTok b tk)).map
        (itemEntryAt Wa F eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length))) =
      Wa.tokEntriesAt F eι Γ₀ gc i s tk U := by
  rcases tk with o | ν
  · have hU1 : U.length ≤ 1 := by
      rw [hU]
      simp only [tokLetters, Sum.elim_inl]
      split <;> omega
    change [itemEntryAt Wa F eι Γ₀ (eι i).val ((U.map Fin.val).zip (codesAt gc s U.length))
        (true, (coeffRows (R.posDim o) (R.posDim o) idCoeff, []))] =
      [Wa.leafEntryAt F eι Γ₀ gc i s U (R.posDim o) idCoeff]
    rw [itemEntryAt_leaf i s U hU1 _ _ idCoeff fun e he q _ => rowsCoeff_coeffRows_id he q]
  · obtain rfl : U = [] := List.length_eq_zero_iff.mp (by simpa [tokLetters] using hU)
    change (nodeTemplateU laws Γ₀ ν).map (itemEntryAt Wa F eι Γ₀ (eι i).val
      ((([] : List (Fin V.pieces)).map Fin.val).zip (codesAt gc s 0))) = Wa.nodeEntriesAt F eι Γ₀ gc i s ν
    unfold nodeTemplateU nodeEntriesAt
    rcases h : R.dOutputs ν with _ | ⟨o₁, _ | ⟨o₂, os⟩⟩
    · simp only [List.map_cons, List.map_nil]
      congr 1
      exact itemEntryAt_leaf i s [] (by simp) _ _ _ fun e he q hq => rowsCoeff_coeffRows _ he hq
    · simp only [List.map_cons, List.map_nil, itemEntryAt_join]
      congr 2
      exact itemEntryAt_leaf i s [] (by simp) _ _ _ fun e he q hq => rowsCoeff_coeffRows _ he hq
    · rw [List.map_map]
      exact List.map_congr_left fun v _ => itemEntryAt_join _ _ v

variable (Wa F eι Γ₀)

/-- **The entries of a list of physical nodes read token by token** from a member code and the pairs of pieces and
class codes: each token at the member code reached after the pieces before it. -/
def progEntriesAt (m : ℕ) : List (PNode R) → List (ℕ × ℕ) → List (EntryU L.K)
  | [], _ => []
  | p :: T, prs => (pTemplateU laws Γ₀ p).map (itemEntryAt Wa F eι Γ₀ m (prs.take (R.pLetters p))) ++
      progEntriesAt (F.memFold eι m ((prs.take (R.pLetters p)).map Prod.fst)) T (prs.drop (R.pLetters p))

variable {Wa F eι Γ₀}

/-- **The entries of the flat preorder read with member codes are the entries read token by token** (Section 15),
when the transport along the word is defined. -/
theorem progEntriesAt_eq (hF : F.Laws) (b : Bool) : ∀ (i : F.ι) (s : ℕ)
    (T : List (Option (Fin R.letters) ⊕ DNode R)) (ps : List (Fin V.pieces)),
    ps.length = (T.map tokLetters).sum → (F.trm i ps).isSome →
    progEntriesAt Wa F eι Γ₀ (eι i).val (T.map (R.physTok b)) ((ps.map Fin.val).zip (codesAt gc s ps.length)) =
      Wa.entriesTok F eι Γ₀ gc i s T ps
  | _, _, [], _, _, _ => rfl
  | i, s, tk :: T, ps, hlen, halive => by
    have hn : tokLetters tk ≤ ps.length := by simp only [List.map_cons, List.sum_cons] at hlen; omega
    have htl : (ps.take (tokLetters tk)).length = tokLetters tk := by simp; omega
    have hsplit : ps = ps.take (tokLetters tk) ++ ps.drop (tokLetters tk) := (List.take_append_drop _ _).symm
    have halive₁ : (F.trm i (ps.take (tokLetters tk))).isSome :=
      isSome_trm_left hF i _ (ps.drop (tokLetters tk)) (by rw [← hsplit]; exact halive)
    have halive₂ : (F.trm (F.nextMember i (ps.take (tokLetters tk))) (ps.drop (tokLetters tk))).isSome :=
      PhaseFamily.trm_right_of_isSome hF i _ _ (by rw [← hsplit]; exact halive)
    have htake : ((ps.map Fin.val).zip (codesAt gc s ps.length)).take (tokLetters tk) =
        ((ps.take (tokLetters tk)).map Fin.val).zip (codesAt gc s (ps.take (tokLetters tk)).length) := by
      rw [zip_take', codesAt_take, htl, List.map_take, Nat.min_eq_left hn]
    have hdrop : ((ps.map Fin.val).zip (codesAt gc s ps.length)).drop (tokLetters tk) =
        ((ps.drop (tokLetters tk)).map Fin.val).zip
          (codesAt gc (s + tokLetters tk) (ps.drop (tokLetters tk)).length) := by
      rw [zip_drop', codesAt_drop, List.map_drop, List.length_drop]
    have hfst : (((ps.take (tokLetters tk)).map Fin.val).zip
        (codesAt gc s (ps.take (tokLetters tk)).length)).map Prod.fst = (ps.take (tokLetters tk)).map Fin.val :=
      List.map_fst_zip (by simp [codesAt])
    rw [List.map_cons, progEntriesAt, pLetters_physTok, htake, hdrop, hfst,
      PhaseFamily.memFold_code eι hF i _ halive₁, template_entriesAt i s b tk _ htl, entriesTok_cons,
      progEntriesAt_eq hF b _ _ T _ (by simp only [List.map_cons, List.sum_cons] at hlen; simp; omega) halive₂]

/-! ## The program -/

variable (Wa F eι Γ₀)

/-- **The entry of an item of a table as a program** (`itemEntryAt`). -/
def itemProgramAt : Program (ItemU (recPres L).K × (ℕ × List (ℕ × ℕ)))
    (EntryU (recPres L).K)
    (prodBitEncoding (itemBits L) entryCtxBits) (entryUBits L) :=
  let I := prodBitEncoding (itemBits L) entryCtxBits
  let it := projectFirst (itemBits L) entryCtxBits
  let ctx := projectSecond (itemBits L) entryCtxBits
  let flag := (projectFirst boolBitEncoding _).comp it
  let rest := (projectSecond boolBitEncoding _).comp it
  let rows := (projectFirst (LeafProg.KLL L) (listBitEncoding (vtermsBits L))).comp rest
  let vsch := (projectSecond (LeafProg.KLL L) (listBitEncoding (vtermsBits L))).comp rest
  let m := (projectFirst NB (listBitEncoding (prodBitEncoding NB NB))).comp ctx
  let chunk := (projectSecond NB (listBitEncoding (prodBitEncoding NB NB))).comp ctx
  let ws := (mapFramedList (projectFirst NB NB)).comp chunk
  let val := (leafProgramAt Wa F eι (Γ₀ ++ lineUnits R)).comp ((ws.fanout m).fanout rows)
  let leafE := ((constant I boolBitEncoding true).fanout (val.fanout (m.fanout chunk))).fanout
    (constant I (joinDataBits (recPres L)) ([], ([], ([], 0))))
  let joinE := ((constant I boolBitEncoding false).fanout
      (constant I (prodBitEncoding (nodeValBits (recPres L)) entryCtxBits) (x₀U (recPres L).K))).fanout
    ((constant I (listBitEncoding (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB)))))
      []).fanout (vsch.fanout (constant I (prodBitEncoding NL NB) ([], 0))))
  (selectByBool (entryUBits L)).comp (flag.fanout (leafE.fanout joinE))

/-- The item program at the members of a family returns the entry of the item at the member `m`. -/
theorem itemProgramAt_run (it : ItemU L.K) (m : ℕ) (chunk : List (ℕ × ℕ)) :
    (itemProgramAt Wa F eι Γ₀).run (it, (m, chunk)) = itemEntryAt Wa F eι Γ₀ m chunk it := by
  obtain ⟨flag, rows, vsch⟩ := it
  simp only [itemProgramAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectByBool_run, itemEntryAt]
  cases flag <;> rfl

/-- **The entries of a token as a program**: the items of the table of its node code at its member code and pairs. -/
def tokProgramAt (C : R.PhysCodes) : Program (Fin C.nodes × (ℕ × List (ℕ × ℕ)))
    (List (EntryU (recPres L).K))
    (prodBitEncoding (finBitEncoding C.nodes) entryCtxBits) (listBitEncoding (entryUBits L)) :=
  letI : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  let tmpl := (finiteFunctionProgram (finBitEncoding C.nodes) (listBitEncoding (itemBits L))
    fun k => pTemplateU laws Γ₀ (C.dec k)).comp (projectFirst (finBitEncoding C.nodes) entryCtxBits)
  (mapFramedList (itemProgramAt Wa F eι Γ₀)).comp ((attachRetainedToFramedList (itemBits L) entryCtxBits).comp
    (tmpl.fanout (projectSecond (finBitEncoding C.nodes) entryCtxBits)))

/-- The token program at the members of a family returns the entry of node `k` of the physical codes. -/
theorem tokProgramAt_run (C : R.PhysCodes) (k : Fin C.nodes) (m : ℕ) (chunk : List (ℕ × ℕ)) :
    (tokProgramAt Wa F eι Γ₀ C).run (k, (m, chunk)) =
      (pTemplateU laws Γ₀ (C.dec k)).map (itemEntryAt Wa F eι Γ₀ m chunk) := by
  let _inst : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  simp only [tokProgramAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, finiteFunctionProgram_run, List.map_map]
  exact List.map_congr_left fun it _ => itemProgramAt_run Wa F eι Γ₀ it m chunk

/-- **The program of the preorder entries** from programs of the node codes of the flat preorder and of the pairs of
pieces and class codes: the pairs split by the letters of the tokens, the member code of each token reached from `m₀`
along the pieces before it, and the entries of every token. -/
def entriesProgramAt {X : Type} {eX : BitEncoding X} (C : R.PhysCodes) (m₀ : ℕ)
    (tok : Program X (List (Fin C.nodes)) eX (listBitEncoding (finBitEncoding C.nodes)))
    (prs : Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB))) :
    Program X (List (EntryU (recPres L).K)) eX
      (listBitEncoding (entryUBits L)) :=
  letI : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  let PB := prodBitEncoding NB NB
  let FB := finBitEncoding C.nodes
  let lens := (mapFramedList (finiteFunctionProgram FB NB fun k => R.pLetters (C.dec k))).comp tok
  let chunks := (splitLengthsFramedList PB).comp (lens.fanout prs)
  let memAt : Program (ℕ × X) ℕ (prodBitEncoding NB eX) NB :=
    (F.memFoldProgram eι m₀).comp ((mapFramedList (projectFirst NB NB)).comp ((flattenFramedList PB).comp
      ((takeFramedList (listBitEncoding PB)).comp ((projectFirst NB eX).fanout (chunks.comp (projectSecond NB eX))))))
  let mems := mapOver ((rangeLen FB).comp tok) memAt
  let data := (zipFramedListsWithDefault FB entryCtxBits (0, [])).comp
    (tok.fanout ((zipFramedListsWithDefault NB (listBitEncoding PB) []).comp (mems.fanout chunks)))
  (flattenFramedList (entryUBits L)).comp ((mapFramedList (tokProgramAt Wa F eι Γ₀ C)).comp data)

/-- The entries of the tokens with the member codes reached along the chunks before them. -/
theorem flatten_tokensAt (C : R.PhysCodes) : ∀ (m₀ : ℕ) (toks : List (Fin C.nodes)) (prs : List (ℕ × ℕ)),
    ((toks.zip (((List.range toks.length).map fun t => F.memFold eι m₀
        ((((toks.map fun k => R.pLetters (C.dec k)).splitLengths prs).take t).flatten.map Prod.fst)).zip
        ((toks.map fun k => R.pLetters (C.dec k)).splitLengths prs))).map
        fun e => (pTemplateU laws Γ₀ (C.dec e.1)).map (itemEntryAt Wa F eι Γ₀ e.2.1 e.2.2)).flatten =
      progEntriesAt Wa F eι Γ₀ m₀ (toks.map C.dec) prs
  | _, [], _ => rfl
  | m₀, k :: toks, prs => by
    conv_rhs => rw [List.map_cons, progEntriesAt]
    rw [← flatten_tokensAt C (F.memFold eι m₀ ((prs.take (R.pLetters (C.dec k))).map Prod.fst)) toks
      (prs.drop (R.pLetters (C.dec k)))]
    simp only [List.map_cons, List.length_cons, List.range_succ_eq_map, List.splitLengths_cons, List.take_zero,
      List.flatten_nil, List.map_nil, List.zip_cons_cons, List.flatten_cons, List.map_map, Function.comp_def,
      Nat.succ_eq_add_one, List.take_succ_cons, List.map_append, PhaseFamily.memFold_append, PhaseFamily.memFold_nil]

/-- The entries program at the members of a family returns the preorder entries of the tree of the fold, for a start
member at most `M`. -/
theorem entriesProgramAt_run {X : Type} {eX : BitEncoding X} (C : R.PhysCodes) {m₀ : ℕ} (hm₀ : m₀ ≤ M)
    (tok : Program X (List (Fin C.nodes)) eX (listBitEncoding (finBitEncoding C.nodes)))
    (prs : Program X (List (ℕ × ℕ)) eX (listBitEncoding (prodBitEncoding NB NB))) (x : X) :
    (entriesProgramAt Wa F eι Γ₀ C m₀ tok prs).run x =
      progEntriesAt Wa F eι Γ₀ m₀ ((tok.run x).map C.dec) (prs.run x) := by
  rw [← flatten_tokensAt Wa F eι Γ₀ C m₀ (tok.run x) (prs.run x)]
  simp only [entriesProgramAt, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    finiteFunctionProgram_run_eq_fun, splitLengthsFramedList_run, mapOver_run, rangeLen_run, projectFirst_run,
    projectSecond_run, takeFramedList_run, PhaseFamily.memFoldProgram_run F eι hm₀]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp),
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  congr 1
  exact List.map_congr_left fun e _ => tokProgramAt_run Wa F eι Γ₀ C e.1 e.2.1 e.2.2

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
