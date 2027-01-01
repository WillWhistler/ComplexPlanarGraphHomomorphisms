module

public import SymPlGH.Even.Direct.Route.RouteBentStrip
public import SymPlGH.Evaluation.Odd.Record.TransportNest
public import SymPlGH.Evaluation.Odd.Record.TransportWordNode
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Even.Direct.Route.RouteTransportRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrDirP
public import SymPlGH.Evaluation.Odd.Record.StripSupportSeg
public import SymPlGH.Evaluation.Odd.Record.ReachedP

/-!
# The support of the bent strip of a transport at total lines

See Lemma 14.36 (at a word subdivision the support at a column is the union over the visible classes `H` of the
set where `l^(-1)(c)` lies in `H` and the support of the child at its representative `b_H`, by
Lemmas 14.32 and 14.36) and Lemmas 14.32 and 14.37 (the mirror).

The bent strip of a transport is the nested word subdivision of the travelling word around the identity of the current
(`trNest`). At its strip selection, the mirror of a selection of the travelling word followed by a selected word whose
tail has the slots of that selection, its probe row at every column is nonzero when every line letter meets every block
(`routeBentStrip_prow_ne_zero`): the far and dual slots agree since the mirror keeps the slots, the forced block of the
column is defined since the dual letters are total lines (`forcedBlock_isSome`), and the probe row of the identity of a
total line letter is nonzero at every block (`prow_id_ne_zero`). So in the union over the visible
classes at a word subdivision the child condition holds at every class, and the classes cover the reached pairs: at
total lines the support of the bent strip at a column is the domain when the column is reached, and empty otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

/-- **The probe row of the identity of a letter is nonzero at a column where its selected letter has a left block.** -/
theorem prow_id_ne_zero {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {x : Fin R.letters}
    (sl : Σ a : Fin R.letters, Fin (R.readerCount a)) (e : SelWord.letters [sl] = [x]) {b c : Fin M.blocks}
    (hb : M.leftOf [sl] c = some b) : ML.prow (Expr.id [x]) 1 1 [sl] e c ≠ 0 := by
  obtain ⟨a, i⟩ := sl
  obtain rfl : a = x := by simpa [SelWord.letters] using e
  intro h0
  have h1 := ML.prow_id_one_line ⟨a, i⟩ b c hb ⟨0, hsize b⟩ ⟨0, hsize b⟩ ⟨0, hsize c⟩ ⟨0, hsize c⟩
  rw [h0] at h1
  simp at h1

/-- **The forced block of a list of total line letters is defined at every column.** -/
theorem forcedBlock_isSome (hrow : ∀ x, M.isLine x → ∀ (j : Fin (R.readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c') :
    ∀ (ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))), (∀ d ∈ ds, M.isLine d.1) →
      ∀ c, ∃ b, forcedBlock M ds c = some b
  | [], _, c => ⟨c, rfl⟩
  | d :: ds, hl, c => by
      obtain ⟨b₁, hb₁⟩ := M.leftOf_single_total (hl d List.mem_cons_self) d.2 (hrow d.1 (hl d List.mem_cons_self) d.2)
        c
      obtain ⟨b, hb⟩ := forcedBlock_isSome hrow ds (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) b₁
      refine ⟨b, ?_⟩
      simp only [forcedBlock, hb₁, Option.bind_some, hb]

/-- **The probe row of the identity of a letter at the label `1` is nonzero at a column where its selected letter has
a left block.** -/
theorem prow_id_ne_zero_of {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {x : Fin R.letters} (g : R.Perms)
    (hg : g = 1) (sl : Σ a : Fin R.letters, Fin (R.readerCount a)) (e : SelWord.letters [sl] = [x]) {b c : Fin M.blocks}
    (hb : M.leftOf [sl] c = some b) : ML.prow (Expr.id [x]) g 1 [sl] e c ≠ 0 := by
  subst hg
  exact prow_id_ne_zero ML sl e hb

/-- **A selected word spelling a prefix, a letter and a suffix** splits after the prefix into the letter and the
suffix. -/
theorem letters_split_single {fs sv : SelWord R} {A B : List (Fin R.letters)} {x : Fin R.letters}
    (h : SelWord.letters (fs ++ sv) = A ++ ([x] ++ B)) (hlen : fs.length = A.length) :
    ∃ m rest, sv = m :: rest ∧ m.1 = x ∧ rest.map Sigma.fst = B ∧ fs.map Sigma.fst = A := by
  simp only [SelWord.letters, List.map_append] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simpa using hlen)
  cases sv with
  | nil => simp at h2
  | cons m rest =>
      simp only [List.map_cons, List.singleton_append, List.cons.injEq] at h2
      exact ⟨m, rest, rfl, h2.1, h2.2, h1⟩

/-- **The mirror keeps the slots**: a list carried letterwise by `curSel` is paired in order with a list of the same
slots at equal slots. -/
theorem zip_curSel_slots {α : Type} (g : α → Fin R.letters) :
    ∀ (A : List α) (B C : List (Σ a : Fin R.letters, Fin (R.readerCount a))),
      B.map (fun x => x.2.val) = C.map (fun x => x.2.val) →
      ∀ x ∈ List.zip (List.zipWith (fun y x => curSel (g y) x) A B) C, x.1.2.val = x.2.2.val
  | [], _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, x, hx => by simp at hx
  | _ :: _, _ :: _, [], _, x, hx => by simp at hx
  | y :: A, b :: B, c :: C, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (curSel_val _ _).trans h.1
      · exact zip_curSel_slots g A B C h.2 x hx


namespace ProbeTables

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)

/-- **At rows that do not vanish at the columns of `ok` and lie in the bank there, the label of the directions is
defined exactly at the columns of `ok`** (Lemma 14.36 at total lines). -/
theorem stripDir_ne_last_iff {N q : ℕ} (ok : Fin M.blocks → Prop) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow)
    (col : Fin M.blocks) (z : Fin N → Fin q) (hnz : ok col → x col z ≠ 0)
    (hin : ok col → x col z ≠ 0 → ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x col z = μ • P.rep r) :
    P.stripDir ok x col z ≠ Fin.last _ ↔ ok col := by
  classical
  by_cases hok : ok col
  · rw [P.stripDir_of_ok ok x hok z, P.dirOf_ne_last_iff]
    exact ⟨fun _ => hok, fun _ => hin hok (hnz hok)⟩
  · rw [P.stripDir_of_not_ok ok x hok z]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hok⟩

end ProbeTables

section Supports

open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

variable {n q r : ℕ} {ι : Type} (dom : (Fin n → Fin q) → Prop) (base : ℕ → (Fin n → Fin q) → Prop)
  (lab : ℕ → (Fin n → Fin q) → Fin r) (toks : List ℕ) (keys : List ι) (sup : ℕ → ι → Bool)

end Supports


namespace EvenProg

section Labels

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) (Pt : ProbeTables M hsize Λ val)
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trProgram : Program (SymPlGH.Record.Direct.Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (gateEP : Program (SymPlGH.Record.Direct.Letter × ℕ × R.Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits Pt LB))
  (s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)) (WG WI : ℕ) {r : ℕ} (enc : Fin (Pt.n + 1) → Fin r)
  {Context : Type} {bits : BitEncoding Context} {q' : ℕ} {arity : Context → ℕ}
  (tokP : Program Context ℕ bits NB) (isTrP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (inProgram : Program ((Context × ℕ) × List (Fin q')) (LIn T Gl d) (labelQueryBits bits q') (linBits T LB Gl d))
  (c₀ : Fin r)

end Labels

end EvenProg

section Reached

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

variable {nL : ℕ} {H : Type} [Group H] [Fintype H] (Tl : LiftedLetters R nL H) (M : MoritaLines R laws)
  (eH : BitEncoding H) {E : Type} {eE : BitEncoding E} (ρP : Program (E × ℕ) H (prodBitEncoding eE NB) eH)

/-- **The reached test of a key at a token as a program**: whether the column of the key is reached at the lift `ρP` of
the token, false at the numbers that are not columns. -/
def supReachedProgram : Program (E × (ℕ × (ℕ × ℕ))) Bool (keyInBits eE) BB :=
  natCaseProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    (fun c => if h : c < M.blocks then (Tl.reachedProgram M eH).comp ((ρP.comp ((projectFirst _ _).fanout
      ((projectFirst _ _).comp (projectSecond _ _)))).fanout (constant _ (finBitEncoding M.blocks) ⟨c, h⟩))
      else constant _ BB false) (constant _ BB false) M.blocks

/-- At a column the reached test of a key at a token is whether the column is reached at the lift of the token. -/
theorem supReachedProgram_run (e : E) (t : ℕ) (col : Fin M.blocks) (a : ℕ) :
    (supReachedProgram Tl M eH ρP).run (e, (t, (col.val, a))) = true ↔ Tl.Reached M (ρP.run (e, t)) col := by
  simp [supReachedProgram, natCaseProgram_run, col.2]

variable {n q r : ℕ} (toksP : Program E (List ℕ) eE (listBitEncoding NB))
  (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (dS : ℕ) (b₁P : Program E ℕ eE NB)
  (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)

end Reached

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (laws : (TD.datum f conj).Laws)
  (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hfT hc hcs hct hm₀ in
/-- **At total lines the probe row of the bent strip of a transport is nonzero at its strip
selection** (Lemma 14.36 at the
bent strip, Lemmas 14.32 and 14.37): at the mirror over `lo'` of a selection `t` of the travelling word `Y` followed by
a selected word `sv` spelling the rest of the output word, whose tail has the slots of `t`, the probe row of the bent
transport at every column is nonzero, when every line letter meets every block on the left and the letters of the
selection are lines. The far and dual slots agree since the mirror keeps the slots, the forced block of the column
is defined since the dual letters are total lines, and the identity of the current has the label `1` (the labels are
consistent) and a nonzero probe row at every block. -/
theorem routeBentStrip_prow_ne_zero {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (hfar : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q,
      M.isLine (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)))
    (hdual : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q, M.isLine (stateLoT TD s Q a))
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c')
    (lo' : Letter → Fin (TD.datum f conj).letters) (Y : Word)
    (hY : ∀ a ∈ Y, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) (N : ℕ)
    (ℓ₀ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) Y N))
    (hc₀ : (TD.datum f conj).ConsistentNode laws
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) Y N) ℓ₀)
    (t sv : SelWord (TD.datum f conj)) (ht : t.length = Y.length)
    (hsl : sv.tail.map (fun x => x.2.val) = t.map (fun x => x.2.val)) (hlS : ∀ x ∈ sv, M.isLine x.1)
    (h : SelWord.letters (mirSel lo' Y t ++ sv) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])
    (col : Fin M.blocks) :
    ML.prow (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) Y N) ℓ₀ 1 (mirSel lo' Y t ++ sv) h col ≠ 0 := by
  -- the letters of the mirror and of the rest of the selection
  have hmlen : (mirSel lo' Y t).length = Y.length := by
    simp [mirSel, List.length_zipWith, ht]
  obtain ⟨m, rest, rfl, hm, hrest, hfs⟩ := letters_split_single (h.trans (PortNest.stripOut_eq (R := TD.datum f conj)
    (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)) (fun y M => stateLoT TD s M y)
    (stateTrT κ s cur m₀) Y.reverse N [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]))
    (hmlen.trans ((PortNest.length_lettersAt _ _ _ _).trans List.length_reverse).symm)
  have hds : rest.reverse.map Sigma.fst =
      PortNest.lettersAt (stateTrT κ s cur m₀) (fun a Q => stateLoT TD s Q a) Y.reverse N := by
    rw [List.map_reverse, hrest]
    exact List.reverse_reverse _
  have eC : SelWord.letters [m] = [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)] :=
    congrArg (fun x => [x]) hm
  have hlr : rest.length = Y.length := by
    have e := congrArg List.length hrest
    rw [List.length_map] at e
    exact e.trans (List.length_reverse.trans ((PortNest.length_lettersAt _ _ _ _).trans List.length_reverse))
  have hsel : mirSel lo' Y t ++ m :: rest = stripSel (mirSel lo' Y t) rest.reverse [m] := by
    rw [stripSel_eq _ _ _ (by rw [hmlen, List.length_reverse, hlr]), List.reverse_reverse]
    rfl
  rw [MultLines.prow_sv_congr ML _ ℓ₀ 1 hsel (ev' := PortNest.letters_stripSel _ _ _ Y.reverse N _ _ [m] _ hfs hds eC)]
  have hW : ∀ a ∈ Y.reverse, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x := fun a ha =>
    hY a (List.mem_reverse.mp ha)
  -- the bent strip as a nested subdivision
  have hc₀' : (TD.datum f conj).ConsistentNode laws
      (PortNest.nestStrip (portW := fun Q => [stateCl TD s cur m₀ Q])
        (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)) (fun a Q => stateLoT TD s Q a)
        (stateTrT κ s cur m₀)
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) Y.reverse N
        (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]))
      ℓ₀ := hc₀
  -- the child label is `1`
  have hcC := PortNest.consistent_nestCLab (laws := laws) (portW := fun Q => [stateCl TD s cur m₀ Q])
    (fun a Q => stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)) (fun a Q => stateLoT TD s Q a)
    (stateTrT κ s cur m₀)
    (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
      (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
      (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate)) Y.reverse N
    (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) ℓ₀ hc₀'
  have hlm : M.isLine m.1 := hlS m List.mem_cons_self
  refine (routeBentStrip_prow_ne_zero_iff TD H s hTC f conj mate hfT hc laws hcs hct hm₀ ML TQ natT codeT unitT hfar
    hdual (fun a ha Q i c => hrow _ (hfar a ha Q) i c) [m] eC (fun x hx => by
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hlm) Y.reverse hW N
    (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)])
    _ hcC ℓ₀ hc₀' rfl (mirSel lo' Y t) rest.reverse hfs hds 1 col).mpr ⟨?_, ?_⟩
  · refine zip_curSel_slots (fun y => lo' (dualLetter y)) Y.reverse t.reverse rest.reverse ?_
    rw [List.map_reverse, List.map_reverse, ← hsl]
    rfl
  · obtain ⟨b, hb⟩ := forcedBlock_isSome hrow rest.reverse
      (fun d hd => hlS d (List.mem_cons_of_mem _ (List.mem_reverse.mp hd))) col
    refine ⟨b, hb, ?_⟩
    obtain ⟨b', hb'⟩ := M.leftOf_single_total hlm m.2 (hrow _ hlm m.2) b
    exact prow_id_ne_zero_of ML _ hcC m eC hb'


include hfT hc hcs hct hm₀ in
/-- **At total lines the row of the bent strip of a transport at its strip selection is nonzero**
(Lemmas 14.32, 14.36 and 14.37): at a tuple where the mirror of the travelling part of the selected
input followed by the selected output spells
the output word of the bent strip, the tail of the selected output has the slots of the travelling part, and the letters
of the selected output are lines. -/
theorem transportStripRow_ne_zero {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (hfar : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q,
      M.isLine (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)))
    (hdual : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q, M.isLine (stateLoT TD s Q a))
    (hrow : ∀ x, M.isLine x → ∀ (j : Fin ((TD.datum f conj).readerCount x)) (c : Fin M.blocks),
      ∃ c', 0 < M.mult x j c c')
    (Y : Word) (hY : ∀ a ∈ Y, ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) (N : ℕ)
    (ℓ₀ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) Y N))
    (hc₀ : (TD.datum f conj).ConsistentNode laws
      (trNest (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) Y N) ℓ₀)
    {Z : Type} (su sv : Z → SelWord (TD.datum f conj)) (col : Fin M.blocks) (z : Z)
    (ht : ((su z).take Y.length).length = Y.length)
    (hsl : (sv z).tail.map (fun x => x.2.val) = ((su z).take Y.length).map (fun x => x.2.val))
    (hlS : ∀ x ∈ sv z, M.isLine x.1)
    (hlet : SelWord.letters (mirSel TD.lo Y ((su z).take Y.length) ++ sv z) =
      PortNest.stripOut (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
        (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) Y.reverse N
        [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) :
    transportStripRow ML TD.lo Y N ℓ₀ su sv col z ≠ 0 := by
  rw [transportStripRow_of ML TD.lo Y N ℓ₀ su sv col z hlet]
  exact routeBentStrip_prow_ne_zero TD H s hTC f conj mate hfT hc laws hcs hct hm₀ ML TQ natT codeT unitT hfar hdual
    hrow TD.lo Y hY N ℓ₀ hc₀ _ (sv z) ht hsl hlS hlet col


end States


section RouteDirs

end RouteDirs

end SymPlGH.Record.Direct
