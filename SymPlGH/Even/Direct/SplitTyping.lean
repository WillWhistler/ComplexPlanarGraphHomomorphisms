module

public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.TD.TDPiecesRun
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs
public import SymPlGH.Even.Direct.PathTermLists
public import Mathlib.Tactic.Group
public import SymPlGH.Even.Direct.Route.RouteSplitAligned

/-!
# The typing of the read cup and read cap values split at their letter midpoints

Lemmas 14.34 and 14.37 (the slots of a read cap are the genuine duals of its
segments in the reverse order, then the segments; those of a read cup the segments, then their duals), read at the
typed datum of Lemmas 14.24 and 14.37 (every letter of the word is typed at its running lift, and every key
generated this way is typed by the propagation rules).

A term along one path is typed exactly when every reference with letters is typed at the lift of its first letter,
the references placed one after the other by the lengths of their nodes (`typedSelM_iff_refsTypedAt`). When the
references of a term are two lists with one number of letters, the letter midpoint cuts them there up to references
without letters (`refsLen_mid`), so the split value keeps the half of the segments at the places it has in the term.
A port typed at a lift types the other orientation of its node at the lift after its letters (`typesPort_not_of_run`),
so at lifts running along the letters of the split value the genuine dual of every segment, read at the lift at the end
of the segment, is typed with it. Hence a typed read cap or read cup value split at its letter midpoint stays typed
(`typedSelM_capNorm`, `typedSelM_cupNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Lists of references -/

section Refs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (Q : DecoProgram)

/-- **The number of letters of a list of references**: the lengths of their nodes, added. -/
def refsLen {G : Type} (rs : List (ℕ × G × Bool)) : ℕ := (rs.map fun r => Q.len r.1).sum

/-- **The genuine duals of a list of references in the reverse order**: every reference in the other orientation. -/
def refsDual {G : Type} (rs : List (ℕ × G × Bool)) : List (ℕ × G × Bool) :=
  rs.reverse.map fun r => (r.1, r.2.1, !r.2.2)

variable {G : Type}

/-- The empty reference list has length zero. -/
theorem refsLen_nil : refsLen Q ([] : List (ℕ × G × Bool)) = 0 := rfl

/-- The length of references headed by `r` adds the length of `r`. -/
theorem refsLen_cons (r : ℕ × G × Bool) (rs : List (ℕ × G × Bool)) :
    refsLen Q (r :: rs) = Q.len r.1 + refsLen Q rs := by
  simp [refsLen]

/-- The length of concatenated references is the sum. -/
theorem refsLen_append (rs rs' : List (ℕ × G × Bool)) : refsLen Q (rs ++ rs') = refsLen Q rs + refsLen Q rs' := by
  simp [refsLen]

/-- Dualizing references keeps their length. -/
theorem refsLen_dual (rs : List (ℕ × G × Bool)) : refsLen Q (refsDual rs) = refsLen Q rs := by
  simp [refsLen, refsDual, Function.comp_def]

/-- Dualizing a split reference list splits at the flipped entry. -/
theorem refsDual_decomp {rs P S : List (ℕ × G × Bool)} {s : ℕ × G × Bool} (h : rs = P ++ s :: S) :
    refsDual rs = refsDual S ++ (s.1, s.2.1, !s.2.2) :: refsDual P := by
  subst h
  simp [refsDual]

/-- Dualizing references headed by `r` ends with the flipped `r`. -/
theorem refsDual_cons (r : ℕ × G × Bool) (rs : List (ℕ × G × Bool)) :
    refsDual (r :: rs) = refsDual rs ++ [(r.1, r.2.1, !r.2.2)] := by
  simp [refsDual]

/-- **The letter count reaches the letters of a first part exactly**: within the letters of the first of two lists
the references are taken up to a place where exactly those letters are reached. -/
theorem refsLen_take_refsWithin : ∀ (xs ys : List (ℕ × G × Bool)),
    refsLen Q ((xs ++ ys).take (refsWithin Q.len (refsLen Q xs) (xs ++ ys))) = refsLen Q xs
  | [], ys => by cases ys <;> simp [refsWithin, refsLen]
  | r :: xs, ys => by
      have ih := refsLen_take_refsWithin xs ys
      rw [List.cons_append, refsLen_cons]
      simp only [refsWithin]
      split_ifs with h0
      · rw [List.take_zero, refsLen_nil]
        omega
      · rw [Nat.add_sub_cancel_left, List.take_succ_cons, refsLen_cons, ih]

/-- **The letter midpoint of two halves with one number of letters** cuts the references into two parts with the
letters of each half, whether or not the first half ends with references without letters. -/
theorem refsLen_mid {σ : DecoSel R₀ G} {xs ys : List (ℕ × G × Bool)} (hs : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum) :
    refsLen Q (σ.refs.take (midRefs Q.len σ)) = refsLen Q xs ∧
      refsLen Q (σ.refs.drop (midRefs Q.len σ)) = refsLen Q xs := by
  have hsum' : refsLen Q xs = refsLen Q ys := hsum
  have h1 : refsLen Q (σ.refs.take (midRefs Q.len σ)) = refsLen Q xs := by
    have e : (σ.refs.map fun r => Q.len r.1).sum / 2 = refsLen Q xs := by
      have ht : (σ.refs.map fun r => Q.len r.1).sum = refsLen Q xs + refsLen Q ys := by
        rw [hs]
        exact refsLen_append Q xs ys
      rw [ht]
      omega
    unfold midRefs
    rw [e, hs]
    exact refsLen_take_refsWithin Q xs ys
  refine ⟨h1, ?_⟩
  have htot := refsLen_append Q (σ.refs.take (midRefs Q.len σ)) (σ.refs.drop (midRefs Q.len σ))
  rw [List.take_append_drop] at htot
  have htot' : refsLen Q σ.refs = refsLen Q xs + refsLen Q ys := by
    rw [hs]
    exact refsLen_append Q xs ys
  omega

end Refs

/-! ## Terms along one path -/

section Paths

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G G' : Type}

/-- **A cap list is a term along one path.** -/
theorem pathTerm_capSegs_refs (ks : List (ℕ × Bool × G)) : PathTerm (capSegs (R := R₀) ks) := by
  unfold capSegs
  refine CutGraph.pathTerm_catAll _ fun x hx => ?_
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> trivial

/-- **A cup list is a term along one path.** -/
theorem pathTerm_cupSegs_refs (ks : List (ℕ × Bool × G)) : PathTerm (cupSegs (R := R₀) ks) := by
  unfold cupSegs
  refine CutGraph.pathTerm_catAll _ fun x hx => ?_
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> trivial

/-- Shifting references keeps a path term a path term. -/
alias pathTerm_shiftRefs_nodes := SymPlGH.Record.Direct.pathTerm_shiftRefs

/-- **The references of a split read cap value**: the genuine duals of the references after the letter midpoint, in
the reverse order, then those references. -/
theorem refs_capNorm_eq (len : ℕ → ℕ) (σ : DecoSel R₀ G) :
    (capNorm len σ).refs = refsDual (σ.refs.drop (midRefs len σ)) ++ σ.refs.drop (midRefs len σ) := by
  rw [capNorm, refs_capSegs, capMidKeys]
  simp [refsDual, Function.comp_def]

/-- **The references of a split read cup value**: the references before the letter midpoint, then their genuine
duals in the reverse order. -/
theorem refs_cupNorm_eq (len : ℕ → ℕ) (σ : DecoSel R₀ G) :
    (cupNorm len σ).refs = σ.refs.take (midRefs len σ) ++ refsDual (σ.refs.take (midRefs len σ)) := by
  rw [cupNorm, refs_cupSegs, cupMidKeys]
  simp [refsDual, Function.comp_def]

end Paths

/-! ## The letters of the references -/

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (Q : DecoProgram) {G : Type}

/-- **The letters of a reference**: those of the decorated word of its node in its orientation. -/
def segRefLetters (r : ℕ × G × Bool) : List (Fin R₀.letters) := ((decoWordAt Q r.1 r.2.2).map Prod.fst).map lo

/-- **The permutation of the letters of a list of references.** -/
def refsPerm (rs : List (ℕ × G × Bool)) : H := wordPerm T.σ ((rs.map (segRefLetters lo Q)).flatten)

/-- The letters of a segment reference have the length of its node. -/
theorem length_segRefLetters (r : ℕ × G × Bool) : (segRefLetters lo Q r).length = Q.len r.1 := by
  simp [segRefLetters]

/-- The flattened letters of references have the total length of the references. -/
theorem length_flatten_segRefLetters : ∀ rs : List (ℕ × G × Bool),
    ((rs.map (segRefLetters lo Q)).flatten).length = refsLen Q rs
  | [] => rfl
  | r :: rs => by
      rw [List.map_cons, List.flatten_cons, List.length_append, length_flatten_segRefLetters rs, refsLen_cons,
        length_segRefLetters]

/-- **The letters of a term along one path are those of its references.** -/
theorem decoSelLetters_path : ∀ σ : DecoSel R₀ G, PathTerm σ →
    decoSelLetters lo Q σ = (σ.refs.map (segRefLetters lo Q)).flatten
  | .lit s, h => by
      change s = [] at h
      subst h
      rfl
  | .ref j x b, _ => by simp [decoSelLetters, DecoSel.refs, segRefLetters]
  | .cat x y, h => by
      simp only [decoSelLetters, DecoSel.refs, List.map_append, List.flatten_append, decoSelLetters_path x h.1,
        decoSelLetters_path y h.2]
  | .dupRef _ _ _ _, h => h.elim

/-- The letters of a path term have the length of its references. -/
theorem length_decoSelLetters_path {σ : DecoSel R₀ G} (h : PathTerm σ) :
    (decoSelLetters lo Q σ).length = refsLen Q σ.refs := by
  rw [decoSelLetters_path lo Q σ h, length_flatten_segRefLetters]

/-- The empty reference list has trivial permutation. -/
theorem refsPerm_nil : refsPerm T lo Q ([] : List (ℕ × G × Bool)) = 1 := rfl

/-- The permutation of references headed by `r` multiplies by the permutation of `r`. -/
theorem refsPerm_cons (r : ℕ × G × Bool) (rs : List (ℕ × G × Bool)) :
    refsPerm T lo Q (r :: rs) = refsPerm T lo Q rs * wordPerm T.σ (segRefLetters lo Q r) := by
  simp only [refsPerm, List.map_cons, List.flatten_cons, wordPerm_append]

/-- The permutation of concatenated references is the product in reverse order. -/
theorem refsPerm_append (rs rs' : List (ℕ × G × Bool)) :
    refsPerm T lo Q (rs ++ rs') = refsPerm T lo Q rs' * refsPerm T lo Q rs := by
  simp only [refsPerm, List.map_append, List.flatten_append, wordPerm_append]

variable {T lo} in
/-- **A reference in the other orientation has the inverse permutation.** -/
theorem wordPerm_segRefLetters_flip (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (r : ℕ × G × Bool) :
    wordPerm T.σ (segRefLetters lo Q (r.1, r.2.1, !r.2.2)) = (wordPerm T.σ (segRefLetters lo Q r))⁻¹ := by
  simp only [segRefLetters]
  rw [wordPerm_decoWordAt_not T lo Q hmate r.1 r.2.2, inv_inv]

variable {T lo} in
/-- **The genuine duals of a list of references in the reverse order have the inverse permutation.** -/
theorem refsPerm_dual (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ rs : List (ℕ × G × Bool), refsPerm T lo Q (refsDual rs) = (refsPerm T lo Q rs)⁻¹
  | [] => by simp [refsPerm, refsDual]
  | r :: rs => by
      simp only [refsDual_cons, refsPerm_append, refsPerm_cons, refsPerm_nil, one_mul, refsPerm_dual hmate rs,
        wordPerm_segRefLetters_flip Q hmate, mul_inv_rev]

/-- **At lifts running along the letters of a list of references, the lift of the first letter of a reference with
letters is the first lift moved by the letters before it.** -/
theorem runsAlong_getD_refs {rs as bs : List (ℕ × G × Bool)} {r : ℕ × G × Bool} {ls : List H}
    (hrun : RunsAlong T ls ((rs.map (segRefLetters lo Q)).flatten)) (he : rs = as ++ r :: bs) (hne : Q.len r.1 ≠ 0) :
    ls.getD (refsLen Q as) 1 = refsPerm T lo Q as * ls.headD 1 := by
  have hlen := length_flatten_segRefLetters lo Q as
  have hsplit : (rs.map (segRefLetters lo Q)).flatten =
      (as.map (segRefLetters lo Q)).flatten ++ (segRefLetters lo Q r ++ (bs.map (segRefLetters lo Q)).flatten) := by
    rw [he, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
  have hr := length_segRefLetters lo Q r
  have hk : refsLen Q as < ((rs.map (segRefLetters lo Q)).flatten).length := by
    rw [hsplit, List.length_append, List.length_append, hlen, hr]
    omega
  rw [hrun _ hk, hsplit, List.take_left' hlen]
  rfl

end Letters

/-! ## The typing of a port in the other orientation -/

section Flip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (Q : DecoProgram)

/-- **A port typed at a lift types its node in the other orientation at the lift after its letters** (Lemma 14.24:
at a turn reverse the order and invert the type change). -/
theorem typesPort_not_of_run (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (j : ℕ) (b : Bool) (u : H)
    (h : TypesPort T lo st tw Q (j, b) u) :
    TypesPort T lo st tw Q (j, !b) (wordPerm T.σ (((decoWordAt Q j b).map Prod.fst).map lo) * u) := by
  cases b
  · simp only [TypesPort, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h ⊢
    rw [wordPerm_decoWordAt_false T lo Q hmate j]
    exact h
  · simp only [TypesPort, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h ⊢
    simp only [decoWordAt, ↓reduceIte]
    rw [inv_mul_cancel_left]
    exact h

end Flip

/-! ## Typed lists of references -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (Q : DecoProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A list of references with members is typed at a list of lifts** (Lemma 14.37): every reference with
letters, read at the lift of its first letter (the references placed one after the other by the lengths of their
nodes), has a port typed by the product of that lift and the twist of its member. -/
def RefsTypedAt (rs : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)) (ls : List H) : Prop :=
  ∀ as r bs, rs = as ++ r :: bs → Q.len r.1 ≠ 0 →
    TypesPort T lo st (fun h => (pv h).right) Q (r.1, r.2.2) (ls.getD (refsLen Q as) 1 * r.2.1.right)

/-- The empty reference list is typed. -/
theorem refsTypedAt_nil (ls : List H) : RefsTypedAt hτ pv lo Q st [] ls := by
  intro as r bs h
  simp at h

/-- A single reference is typed exactly when its port is typed at the first lift. -/
theorem refsTypedAt_singleton (j : ℕ) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (b : Bool) (ls : List H) :
    RefsTypedAt hτ pv lo Q st [(j, x, b)] ls ↔
      (Q.len j ≠ 0 → TypesPort T lo st (fun h => (pv h).right) Q (j, b) (ls.getD 0 1 * x.right)) := by
  constructor
  · intro h hne
    exact h [] (j, x, b) [] rfl hne
  · intro h as r bs he hne
    rcases as with _ | ⟨a, as⟩
    · simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact h hne
    · simp at he

/-- Concatenated references are typed exactly when both parts are, with the lifts split. -/
theorem refsTypedAt_append (rx ry : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)) (ls : List H) :
    RefsTypedAt hτ pv lo Q st (rx ++ ry) ls ↔
      RefsTypedAt hτ pv lo Q st rx ls ∧ RefsTypedAt hτ pv lo Q st ry (ls.drop (refsLen Q rx)) := by
  constructor
  · intro h
    refine ⟨fun as r bs he hne => ?_, fun as r bs he hne => ?_⟩
    · exact h as r (bs ++ ry) (by rw [he, List.append_assoc, List.cons_append]) hne
    · have := h (rx ++ as) r bs (by rw [he, List.append_assoc]) hne
      rw [getD_drop_list, ← refsLen_append]
      exact this
  · rintro ⟨h1, h2⟩ as r bs he hne
    rcases List.append_eq_append_iff.mp he with ⟨a', has, hry⟩ | ⟨c', hrx, hc⟩
    · have := h2 a' r bs hry hne
      rw [getD_drop_list, ← refsLen_append, ← has] at this
      exact this
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hrx
          simp only [List.nil_append] at hc
          subst hrx
          have := h2 [] r bs hc.symm hne
          rwa [getD_drop_list, refsLen_nil, Nat.add_zero] at this
      | cons c c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          exact h1 _ _ _ hrx hne

/-- **A term along one path is typed at the lifts of its letters exactly when its references are.** -/
theorem typedSelM_iff_refsTypedAt : ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
    PathTerm σ → (TypedSelM hτ pv lo Q st σ ls ↔ RefsTypedAt hτ pv lo Q st σ.refs ls)
  | .lit _, ls, _ => ⟨fun _ => refsTypedAt_nil hτ pv lo Q st ls, fun _ => trivial⟩
  | .ref j x b, ls, _ => by
      rw [show (DecoSel.ref j x b : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).refs = [(j, x, b)] from rfl,
        refsTypedAt_singleton]
      show ((decoWordAt Q j b).length ≠ 0 →
        TypesPort T lo st (fun h => (pv h).right) Q (j, b) (ls.headD 1 * x.right)) ↔ _
      rw [length_decoWordAt, headD_eq_getD_zero]
  | .cat x y, ls, h => by
      have ex := typedSelM_iff_refsTypedAt x ls h.1
      have ey := typedSelM_iff_refsTypedAt y (ls.drop (refsLen Q x.refs)) h.2
      rw [show (DecoSel.cat x y).refs = x.refs ++ y.refs from rfl, refsTypedAt_append, ← ex, ← ey,
        ← length_decoSelLetters_path lo Q h.1]
      exact Iff.rfl
  | .dupRef _ _ _ _, _, h => h.elim

/-- **The genuine duals of typed references are typed** at lifts where the lift of the dual of every reference with
letters is the lift after the letters of the reference. -/
theorem refsTypedAt_dual (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    {rs : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)} {ls ls' : List H}
    (hty : RefsTypedAt hτ pv lo Q st rs ls)
    (hlift : ∀ P s S, rs = P ++ s :: S → Q.len s.1 ≠ 0 →
      ls'.getD (refsLen Q S) 1 = wordPerm T.σ (segRefLetters lo Q s) * ls.getD (refsLen Q P) 1) :
    RefsTypedAt hτ pv lo Q st (refsDual rs) ls' := by
  intro as r bs he hne
  unfold refsDual at he
  obtain ⟨as0, l2, hrev, has, hl2⟩ := List.map_eq_append_iff.mp he
  obtain ⟨s, bs0, rfl, hs, -⟩ := List.map_eq_cons_iff.mp hl2
  have hrs : rs = bs0.reverse ++ s :: as0.reverse := by
    have := congrArg List.reverse hrev
    simpa using this
  subst hs
  have hne' : Q.len s.1 ≠ 0 := hne
  have ht := hty _ s _ hrs hne'
  have hl := hlift _ s _ hrs hne'
  have hlen : refsLen Q as = refsLen Q as0.reverse := by
    rw [← has]
    simp [refsLen, Function.comp_def]
  rw [hlen, hl, mul_assoc]
  exact typesPort_not_of_run T lo st _ Q hmate s.1 s.2.2 _ ht

/-- **The references of a split read cap value are typed** (Lemma 14.34 at the typed datum): the segments keep the
places they have in the typed term, and the dual of every segment is read at the lift at the end of the segment when
the lifts run along the letters of the split value. -/
theorem refsTypedAt_capCore (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    {As Bs : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)} {ls : List H} (hAB : refsLen Q As = refsLen Q Bs)
    (hty : RefsTypedAt hτ pv lo Q st (As ++ Bs) ls)
    (hrun : RunsAlong T ls (((refsDual Bs ++ Bs).map (segRefLetters lo Q)).flatten)) :
    RefsTypedAt hτ pv lo Q st (refsDual Bs ++ Bs) ls := by
  rw [refsTypedAt_append] at hty ⊢
  refine ⟨refsTypedAt_dual hτ pv lo Q st hmate hty.2 fun P s S he hne => ?_, ?_⟩
  · have h1 := runsAlong_getD_refs T lo Q hrun (as := refsDual S) (r := (s.1, s.2.1, !s.2.2))
      (bs := refsDual P ++ Bs) (by rw [refsDual_decomp he, List.append_assoc, List.cons_append]) hne
    have h2 := runsAlong_getD_refs T lo Q hrun (as := refsDual Bs ++ P) (r := s) (bs := S)
      (by rw [List.append_assoc, ← he]) hne
    have e2 : refsLen Q As + refsLen Q P = refsLen Q (refsDual Bs ++ P) := by
      rw [refsLen_append, refsLen_dual, hAB]
    rw [getD_drop_list, e2, h2, ← refsLen_dual Q S, h1, he]
    simp only [refsPerm_append, refsPerm_dual Q hmate, refsPerm_cons]
    group
  · rw [refsLen_dual, ← hAB]
    exact hty.2

/-- **The references of a split read cup value are typed** (Lemma 14.34 at the typed datum): the segments keep their
places, and the dual of every segment is read at the lift at the end of the segment when the lifts run along the
letters of the split value. -/
theorem refsTypedAt_cupCore (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    {As Bs : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)} {ls : List H}
    (hty : RefsTypedAt hτ pv lo Q st (As ++ Bs) ls)
    (hrun : RunsAlong T ls (((As ++ refsDual As).map (segRefLetters lo Q)).flatten)) :
    RefsTypedAt hτ pv lo Q st (As ++ refsDual As) ls := by
  rw [refsTypedAt_append] at hty ⊢
  refine ⟨hty.1, refsTypedAt_dual hτ pv lo Q st hmate hty.1 fun P s S he hne => ?_⟩
  have h1 := runsAlong_getD_refs T lo Q hrun (as := P) (r := s) (bs := S ++ refsDual As)
    (by rw [he, List.append_assoc, List.cons_append]) hne
  have h2 := runsAlong_getD_refs T lo Q hrun (as := As ++ refsDual S) (r := (s.1, s.2.1, !s.2.2))
    (bs := refsDual P) (by rw [refsDual_decomp he, List.append_assoc]) hne
  have e : refsLen Q As + refsLen Q S = refsLen Q (As ++ refsDual S) := by
    rw [refsLen_append, refsLen_dual]
  rw [getD_drop_list, e, h2, h1, he]
  simp only [refsPerm_append, refsPerm_dual Q hmate, refsPerm_cons]
  group

/-- **A typed read cap value split at its letter midpoint is typed** (Lemmas 14.34 and 14.37 at the typed datum
of Lemma 14.24): when the references of the value are two halves with one number of letters and the lifts run
along the
letters of the split value, the segments after the midpoint keep their places and every genuine dual is read at the
lift at the end of its segment. -/
theorem typedSelM_capNorm (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    {σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    {xs ys : List (ℕ × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) × Bool)} (hp : PathTerm σ) (hs : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => Q.len r.1).sum = (ys.map fun r => Q.len r.1).sum) {ls : List H}
    (hty : TypedSelM hτ pv lo Q st σ ls) (hrun : RunsAlong T ls (decoSelLetters lo Q (capNorm Q.len σ))) :
    TypedSelM hτ pv lo Q st (capNorm Q.len σ) ls := by
  obtain ⟨hA, hB⟩ := refsLen_mid Q hs hsum
  have hpc : PathTerm (capNorm Q.len σ) := pathTerm_capSegs_refs _
  rw [decoSelLetters_path lo Q _ hpc, refs_capNorm_eq] at hrun
  have h := (typedSelM_iff_refsTypedAt hτ pv lo Q st σ ls hp).mp hty
  rw [← List.take_append_drop (midRefs Q.len σ) σ.refs] at h
  rw [typedSelM_iff_refsTypedAt hτ pv lo Q st _ ls hpc, refs_capNorm_eq]
  exact refsTypedAt_capCore hτ pv lo Q st hmate (hA.trans hB.symm) h hrun

/-- **A typed read cup value split at its letter midpoint is typed** (Lemmas 14.34 and 14.37 at the typed datum
of Lemma 14.24): the segments before the midpoint keep their places and every genuine dual is read at the lift
at the end
of its segment. No condition on the halves is needed: the segments come first. -/
theorem typedSelM_cupNorm (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    {σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ) {ls : List H}
    (hty : TypedSelM hτ pv lo Q st σ ls) (hrun : RunsAlong T ls (decoSelLetters lo Q (cupNorm Q.len σ))) :
    TypedSelM hτ pv lo Q st (cupNorm Q.len σ) ls := by
  have hpc : PathTerm (cupNorm Q.len σ) := pathTerm_cupSegs_refs _
  rw [decoSelLetters_path lo Q _ hpc, refs_cupNorm_eq] at hrun
  have h := (typedSelM_iff_refsTypedAt hτ pv lo Q st σ ls hp).mp hty
  rw [← List.take_append_drop (midRefs Q.len σ) σ.refs] at h
  rw [typedSelM_iff_refsTypedAt hτ pv lo Q st _ ls hpc, refs_cupNorm_eq]
  exact refsTypedAt_cupCore hτ pv lo Q st hmate h hrun

end Typed

end SymPlGH.Record.Direct
