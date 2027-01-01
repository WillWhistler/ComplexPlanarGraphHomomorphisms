module

public import SymPlGH.Evaluation.Odd.Record.LiftedIdRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalHandles
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The leaf programs of the identities at the typed datum

Lemma 14.37, at the typed datum of the route (Lemma 14.37).

**The identity leaves.** The row of the identity of a selected word at a twist is the tensor step of the row of its
first letter with the row of the rest (`fullRowOf_id_append`, `tensE_id_step`). So the identity leaf of a selected word
is computed letter by letter from entries of the rows of the letters and of the empty word (`idWordCol`): one tensor
step per letter, a capped fold over the reversed word (`idWordColProgram`, `idWordColProgram_run`), of weight linear in the size of
the word (`cw_idWordCol_le`). The leaves of the evaluator read the identities by this column and every other leaf by a
given leaf function (`leafWithId`; `leafWithId_id`). Where the letters are lines and the realised rows lie in the lines,
the column represents the row of the identity at the output word of the node (`idWordCol_rep`), so the leaves of
`leafWithId` represent their rows at line words when the other leaves do (`leafWithId_rep`). With the entries of the
rows of the letters and of the empty word chosen where they are represented (`idLetR`, `idNilR`), the letters and the
empty word represent their rows under the bank of these rows (`idLetR_rep`, `idNilR_rep`).

**The identity rows at the lifts.** The columns of the identities of single letters and of the empty word at lifts are
functions on finite sets (a lift, a label, a twist and a letter), so they are fixed tables (`tableLetP`,
`tableEmptyP`) of bounded weight (`idRowsK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The column of the identity of a selected word -/

section IdWord

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (letR : R.Perms → (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin M.blocks → Tb.Entry)
  (nilR : R.Perms → Fin M.blocks → Tb.Entry)

/-- **The column of the identity of a selected word at a twist** (Lemma 14.37): the tensor steps of the
columns of its letters at the twist, ending at the column of the empty word. -/
def idWordCol (h : R.Perms) : SelWord R → Fin M.blocks → Tb.Entry
  | [] => nilR h
  | x :: su => tensCol Tb (letR h x) (idWordCol h su)

/-- One letter of the column fold: the twist is kept and the column becomes the tensor step of the column of the
letter with it. -/
def idWordStep (st : R.Perms × (Fin M.blocks → Tb.Entry)) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    R.Perms × (Fin M.blocks → Tb.Entry) :=
  (st.1, tensCol Tb (letR st.1 x) st.2)

/-- **The column fold over the reversed word** gives the column of the identity. -/
theorem foldl_idWordStep (h : R.Perms) : ∀ su : SelWord R,
    su.reverse.foldl (idWordStep Tb letR) (h, nilR h) = (h, idWordCol Tb letR nilR h su)
  | [] => rfl
  | x :: su => by
      rw [List.reverse_cons, List.foldl_append, foldl_idWordStep h su]
      rfl

variable (LB : LedgerOps Λ)

/-- The largest weight of the columns of the letters and of the empty word. -/
def idWordK0 : ℕ :=
  max (Finset.univ.sup fun p : R.Perms × (Σ a : Fin R.letters, Fin (R.readerCount a)) => cw Tb LB (letR p.1 p.2))
    (Finset.univ.sup fun h : R.Perms => cw Tb LB (nilR h))

/-- The letter row has bounded width. -/
theorem cw_letR_le (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    cw Tb LB (letR h x) ≤ idWordK0 Tb letR nilR LB :=
  le_max_of_le_left (Finset.le_sup (f := fun p : R.Perms × (Σ a : Fin R.letters, Fin (R.readerCount a)) =>
    cw Tb LB (letR p.1 p.2)) (Finset.mem_univ (h, x)))

/-- The empty row has bounded width. -/
theorem cw_nilR_le (h : R.Perms) : cw Tb LB (nilR h) ≤ idWordK0 Tb letR nilR LB :=
  le_max_of_le_right (Finset.le_sup (f := fun h : R.Perms => cw Tb LB (nilR h)) (Finset.mem_univ h))

/-- **The column fold keeps the twist and adds at most two to the weight of the column per letter.** -/
theorem idWordStep_inv : ∀ (xs : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (st : R.Perms × (Fin M.blocks → Tb.Entry)) (m : ℕ),
    cw Tb LB st.2 ≤ idWordK0 Tb letR nilR LB + tensW Tb LB + 2 * m →
      (xs.foldl (idWordStep Tb letR) st).1 = st.1 ∧
        cw Tb LB (xs.foldl (idWordStep Tb letR) st).2 ≤ idWordK0 Tb letR nilR LB + tensW Tb LB + 2 * (m + xs.length)
  | [], _, _, hst => ⟨rfl, hst⟩
  | x :: xs, st, m, hst => by
      have h1 : cw Tb LB (idWordStep Tb letR st x).2 ≤ idWordK0 Tb letR nilR LB + tensW Tb LB + 2 * (m + 1) := by
        have h2 := cw_tensCol Tb LB (letR st.1 x) st.2
        have h3 := cw_letR_le Tb letR nilR LB st.1 x
        show cw Tb LB (tensCol Tb (letR st.1 x) st.2) ≤ _
        omega
      obtain ⟨e, hw⟩ := idWordStep_inv xs (idWordStep Tb letR st x) (m + 1) h1
      rw [List.foldl_cons, List.length_cons]
      exact ⟨e, by omega⟩

/-- **The weight of the column of the identity of a selected word** is at most the weight of the columns of the
letters and of the empty word, the weight of the tensor table, and two per letter. -/
theorem cw_idWordCol_length (h : R.Perms) (su : SelWord R) :
    cw Tb LB (idWordCol Tb letR nilR h su) ≤ idWordK0 Tb letR nilR LB + tensW Tb LB + 2 * su.length := by
  have := (idWordStep_inv Tb letR nilR LB su.reverse (h, nilR h) 0
    ((cw_nilR_le Tb letR nilR LB h).trans (by omega))).2
  rw [foldl_idWordStep, List.length_reverse] at this
  simpa using this

/-- The constant of the weight of the identity leaves. -/
def idWordLK : ℕ := idWordK0 Tb letR nilR LB + tensW Tb LB + 2

/-- **The weight of the column of the identity is linear in the size of the selected word** (the hypothesis `hleafW`
of the walk). -/
theorem cw_idWordCol_le (h : R.Perms) (su : SelWord R) :
    cw Tb LB (idWordCol Tb letR nilR h su) ≤ idWordLK Tb letR nilR LB * ((swBits (R := R)).size su + 1) := by
  have h1 := cw_idWordCol_length Tb letR nilR LB h su
  have h2 : su.length ≤ (swBits (R := R)).size su := length_le_listBitEncodingSize _ su
  have h3 : idWordLK Tb letR nilR LB * ((swBits (R := R)).size su + 1) =
      idWordLK Tb letR nilR LB * (swBits (R := R)).size su + idWordLK Tb letR nilR LB := by ring
  have h4 : 2 * (swBits (R := R)).size su ≤ idWordLK Tb letR nilR LB * (swBits (R := R)).size su :=
    Nat.mul_le_mul_right _ (by unfold idWordLK; omega)
  unfold idWordLK at h3 h4 ⊢
  omega

/-! ### The column as a program -/

/-- The encoding of the state of the column fold: the twist and the column. -/
abbrev idWordStateBits : BitEncoding (R.Perms × (Fin M.blocks → Tb.Entry)) :=
  prodBitEncoding (permsBits (R := R)) (colBits Tb LB)

/-- **One letter of the column fold as a program**: the column of the letter read off a fixed table. -/
def idWordStepProgram : Program ((R.Perms × (Fin M.blocks → Tb.Entry)) × (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (R.Perms × (Fin M.blocks → Tb.Entry)) (prodBitEncoding (idWordStateBits Tb LB) slotBits) (idWordStateBits Tb LB) :=
  let X := prodBitEncoding (idWordStateBits Tb LB) (slotBits (R := R))
  let st : Program _ (R.Perms × (Fin M.blocks → Tb.Entry)) X (idWordStateBits Tb LB) := projectFirst _ _
  let hh : Program _ R.Perms X permsBits := (projectFirst _ _).comp st
  let col : Program _ (Fin M.blocks → Tb.Entry) X (colBits Tb LB) := (projectSecond _ _).comp st
  let x : Program _ (Σ a : Fin R.letters, Fin (R.readerCount a)) X slotBits := projectSecond _ _
  let lcol : Program _ (Fin M.blocks → Tb.Entry) X (colBits Tb LB) :=
    (ofFiniteDomain (prodBitEncoding permsBits slotBits) (colBits Tb LB) fun p => letR p.1 p.2).comp (hh.fanout x)
  hh.fanout ((tensColProgram Tb LB).comp (lcol.fanout col))

/-- Running the program `idWordStepProgram Tb letR LB` on `(st, x)` returns `idWordStep Tb letR st x`. -/
theorem idWordStepProgram_run (st : R.Perms × (Fin M.blocks → Tb.Entry)) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    (idWordStepProgram Tb letR LB).run (st, x) = idWordStep Tb letR st x := by
  simp only [idWordStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, tensColProgram_run, idWordStep]

/-- Folding the identity word step program is folding the identity word step. -/
theorem idWordStepProgram_foldl : ∀ (xs : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (st : R.Perms × (Fin M.blocks → Tb.Entry)),
    xs.foldl (fun s x => (idWordStepProgram Tb letR LB).run (s, x)) st = xs.foldl (idWordStep Tb letR) st
  | [], _ => rfl
  | x :: xs, st => by
      rw [List.foldl_cons, idWordStepProgram_run, idWordStepProgram_foldl xs, List.foldl_cons]

/-- The constant of the cap of the column fold. -/
def idWordCap : ℕ :=
  16 * ((M.blocks + 1) * (LB.sizeK + 1) * (idWordK0 Tb letR nilR LB + tensW Tb LB + 0 + finK Tb + 8))

/-- **The column of the identity of a selected word as a program** (`idWordCol`): a capped fold over the reversed word
with one tensor step per letter, from the column of the empty word read off a fixed table. -/
def idWordColProgram : Program (R.Perms × SelWord R) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB) :=
  let I := prodBitEncoding (permsBits (R := R)) (swBits (R := R))
  let hh : Program _ R.Perms I permsBits := projectFirst _ _
  let su : Program _ (SelWord R) I swBits := projectSecond _ _
  let init : Program _ (R.Perms × (Fin M.blocks → Tb.Entry)) I (idWordStateBits Tb LB) :=
    hh.fanout ((ofFiniteDomain permsBits (colBits Tb LB) nilR).comp hh)
  let ents : Program _ (SelWord R) I swBits := (reverseFramedList slotBits).comp su
  (projectSecond permsBits (colBits Tb LB)).comp
    ((boundedFold (idWordStateBits Tb LB) slotBits (idWordStepProgram Tb letR LB) (1, fun _ => none)
      (idWordCap Tb letR nilR LB) 1).comp (init.fanout ents))

/-- **The program gives the column of the identity of every selected word at every twist** (the hypothesis `hleafP`
of the walk). -/
theorem idWordColProgram_run (h : R.Perms) (su : SelWord R) :
    (idWordColProgram Tb letR nilR LB).run (h, su) = idWordCol Tb letR nilR h su := by
  have e1 : (idWordColProgram Tb letR nilR LB).run (h, su) =
      ((boundedFold (idWordStateBits Tb LB) slotBits (idWordStepProgram Tb letR LB) (1, fun _ => none)
        (idWordCap Tb letR nilR LB) 1).run ((h, nilR h), su.reverse)).2 := by
    simp only [idWordColProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      reverseFramedList_run, ofFiniteDomain_run]
  rw [e1, boundedFold_run]
  · rw [idWordStepProgram_foldl, foldl_idWordStep]
  · intro consumed remaining hsplit
    have hst : stateAfter (idWordStepProgram Tb letR LB).run (h, nilR h) consumed =
        consumed.foldl (idWordStep Tb letR) (h, nilR h) :=
      idWordStepProgram_foldl Tb letR LB consumed _
    rw [hst]
    obtain ⟨henv, hw⟩ := idWordStep_inv Tb letR nilR LB consumed (h, nilR h) 0
      ((cw_nilR_le Tb letR nilR LB h).trans (by omega))
    generalize consumed.foldl (idWordStep Tb letR) (h, nilR h) = st at henv hw ⊢
    obtain ⟨g, col⟩ := st
    change g = h at henv
    change cw Tb LB col ≤ _ at hw
    subst henv
    have hlen : consumed.length ≤ (listBitEncoding (slotBits (R := R))).size su.reverse := by
      have h1 := congrArg List.length hsplit
      simp only [List.length_append] at h1
      have h2 := length_le_listBitEncodingSize (slotBits (R := R)) su.reverse
      omega
    have hcol := col_size_le Tb LB col
    simp only [idWordStateBits, prodBitEncoding_size]
    have key := idColCap_arith (N := 2 * (2 * (permsBits (R := R)).size g + 1 + (colBits Tb LB).size (nilR g)) + 1 +
      (listBitEncoding (slotBits (R := R))).size su.reverse) (E := (permsBits (R := R)).size g)
      (k := consumed.length) (c := cw Tb LB col) (W := idWordK0 Tb letR nilR LB + tensW Tb LB) (lS := 0) (KH := 0)
      (by omega) (by omega) (by omega) le_rfl hcol
    unfold idWordCap
    exact le_trans (by omega) key

/-! ### The leaves with the identities read by the column -/

variable (base : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
  R.Perms → SelWord R → Fin M.blocks → Tb.Entry)

/-- **The leaves with the identities read letter by letter**: an identity leaf is read by the column of the identity
of its selected word, every other leaf by `base`. -/
def leafWithId : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → Tb.Entry
  | _, _, .coupon k, ℓ, h, su, c => base (.coupon k) ℓ h su c
  | _, _, .id _, _, h, su, c => idWordCol Tb letR nilR h su c
  | _, _, .read a, ℓ, h, su, c => base (.read a) ℓ h su c
  | _, _, .comp f g, ℓ, h, su, c => base (.comp f g) ℓ h su c
  | _, _, .tensor f g, ℓ, h, su, c => base (.tensor f g) ℓ h su c

/-- Whether an expression is an identity. -/
def isIdExpr : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → Bool
  | _, _, .id _ => true
  | _, _, _ => false

end IdWord

/-! ## The column represents the row of the identity -/

section IdRep

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (letR : R.Perms → (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin M.blocks → Tb.Entry)
  (nilR : R.Perms → Fin M.blocks → Tb.Entry)

/-- **The column of the identity of a selected word represents its row** (Lemma 14.37): where its letters
are lines, the entries of its letters and of the empty word at the twist represent their rows, and every realised row
of a line expression at its output word lies in the lines (`tensE_id_step`). -/
theorem idWordCol_rep
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (h : R.Perms)
    (hlet : ∀ (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks), M.isLine x.1 →
      Tb.Represents (letR h x c) (W.fullRowOf hsize (Expr.id [x.1]) (1 : R.Perms) h [x] (SelWord.move h [x]) rfl
        (SelWord.letters_move h [x]) c))
    (hnil : ∀ c : Fin M.blocks, Tb.Represents (nilR h c)
      (W.fullRowOf hsize (Expr.id []) (1 : R.Perms) h [] [] rfl rfl c)) :
    ∀ su : SelWord R, (∀ a ∈ su.letters, M.isLine a) → ∀ (eu : su.letters = su.letters)
      (ev : (SelWord.move h su).letters = su.letters) (c : Fin M.blocks),
      Tb.Represents (idWordCol Tb letR nilR h su c)
        (W.fullRowOf hsize (Expr.id su.letters) (1 : R.Perms) h su (SelWord.move h su) eu ev c)
  | [], _, _, _, c => hnil c
  | x :: su, hl, eu, ev, c => by
      have ih := idWordCol_rep hbank h hlet hnil su (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      have hx : ∀ (c₁ : Fin M.blocks) (e₁ : SelWord.letters ((x :: su).take [x.1].length) = [x.1])
          (ev₁ : (SelWord.move (1 * h) ((x :: su).take [x.1].length)).letters = [x.1]),
          Tb.Represents (letR h x c₁) (W.fullRowOf hsize (Expr.id [x.1]) (1 : R.Perms) (1 * h)
            ((x :: su).take [x.1].length) (SelWord.move (1 * h) ((x :: su).take [x.1].length)) e₁ ev₁ c₁) := by
        intro c₁ e₁
        rw [one_mul]
        intro _
        exact hlet x c₁ (hl x.1 List.mem_cons_self)
      exact tensE_id_step (couponOut := couponOut) W hbank (u := [x.1]) (u' := SelWord.letters su) rfl hl h (x :: su)
        eu ev c (letR h x) (idWordCol Tb letR nilR h su c) hx (fun e₂ ev₂ => ih e₂ ev₂ c)

variable (base : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
  R.Perms → SelWord R → Fin M.blocks → Tb.Entry) {carries : Fin R.signature.coupons → Bool}

/-- **The leaves with the identities read letter by letter represent their rows at line expressions** (the leaf
hypothesis of the evaluator at its output word, Lemma 14.37): an identity leaf by `idWordCol_rep`, every other leaf as
`base` does. -/
theorem leafWithId_rep
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hlet : ∀ (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks), M.isLine x.1 →
      Tb.Represents (letR h x c) (W.fullRowOf hsize (Expr.id [x.1]) (1 : R.Perms) h [x] (SelWord.move h [x]) rfl
        (SelWord.letters_move h [x]) c))
    (hnil : ∀ (h : R.Perms) (c : Fin M.blocks), Tb.Represents (nilR h c)
      (W.fullRowOf hsize (Expr.id []) (1 : R.Perms) h [] [] rfl rfl c))
    (hbase : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      isIdExpr e = false → e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (base e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (leafWithId Tb letR nilR base e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)
  | _, _, .id w, ℓ, h, su, sv, eu, ev, c, _, hc, hl, hsv => by
      change ℓ = 1 at hc
      change sv = SelWord.move h su at hsv
      subst hc hsv eu
      exact idWordCol_rep Tb W letR nilR hbank h (hlet h) (hnil h) su hl rfl ev c
  | _, _, .coupon k, ℓ, h, su, sv, eu, ev, c, hs, hc, hl, hsv => hbase _ ℓ h su sv eu ev c rfl hs hc hl hsv
  | _, _, .read a, ℓ, h, su, sv, eu, ev, c, hs, hc, hl, hsv => hbase _ ℓ h su sv eu ev c rfl hs hc hl hsv
  | _, _, .comp f g, ℓ, h, su, sv, eu, ev, c, hs, hc, hl, hsv => hbase _ ℓ h su sv eu ev c rfl hs hc hl hsv
  | _, _, .tensor f g, ℓ, h, su, sv, eu, ev, c, hs, hc, hl, hsv => hbase _ ℓ h su sv eu ev c rfl hs hc hl hsv

variable (hsize) in
/-- **The row of the identity of a selected word at a twist**, at its output word. -/
def idRowR (h : R.Perms) (su : SelWord R) (c : Fin M.blocks) : M.FullRow :=
  W.fullRowOf hsize (Expr.id su.letters) (1 : R.Perms) h su (SelWord.move h su) rfl (SelWord.letters_move h su) c

/-- **The entry of the row of the identity of a letter**: an entry representing it where there is one. -/
def idLetR (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) : Tb.Entry :=
  Tb.rowEntry (idRowR hsize W h [x] c)

/-- **The entry of the row of the identity of the empty word**: an entry representing it where there is one. -/
def idNilR (h : R.Perms) (c : Fin M.blocks) : Tb.Entry := Tb.rowEntry (idRowR hsize W h [] c)

/-- The identity letter row represents the full row of the identity on the letter. -/
theorem idLetR_rep {h : R.Perms} {x : Σ a : Fin R.letters, Fin (R.readerCount a)} {c : Fin M.blocks}
    (hx : ∃ y : Tb.Entry, Tb.Represents y (idRowR hsize W h [x] c)) :
    Tb.Represents (idLetR Tb W h x c) (W.fullRowOf hsize (Expr.id [x.1]) (1 : R.Perms) h [x] (SelWord.move h [x]) rfl
      (SelWord.letters_move h [x]) c) :=
  Tb.rowEntry_rep hx

/-- The identity empty row represents the full row of the identity on the empty word. -/
theorem idNilR_rep {h : R.Perms} {c : Fin M.blocks} (hx : ∃ y : Tb.Entry, Tb.Represents y (idRowR hsize W h [] c)) :
    Tb.Represents (idNilR Tb W h c) (W.fullRowOf hsize (Expr.id []) (1 : R.Perms) h [] [] rfl rfl c) :=
  Tb.rowEntry_rep hx

end IdRep

/-! ## The identity rows at the lifts as tables -/

section Tables

open SymPlGH.Record.Direct (liftBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) {n : ℕ} (readers : Fin n → ℕ) {H : Type} [Fintype H]
  (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry)

end Tables

end SymPlGH.Evaluation.Odd.Record.EvenProg
