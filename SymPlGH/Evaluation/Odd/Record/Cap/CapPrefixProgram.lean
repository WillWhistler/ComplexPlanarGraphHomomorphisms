module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixAtom
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePrinters
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermSpine
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepTests
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The prefix test at an atom as a program

Lemma 15.23 (the prefix test along the caps), Lemma 15.23 (the zero test of
the partial overlap), Lemma 15.17 (the atoms reached along the pieces), Lemma 15.23.

The local tests of the first `n` caps at an atom (`WholeLifts.CapLiveAt`) are read on the original word of pieces: a
returning cap does not change the atom reached along a word (`WholeLifts.trm_delete_cap`), so the atom reached before
a cap along the current word is the atom reached along the original word up to the first input of the cap, and the
tests become the local test of every cap at its positions in the original word (`WholeLifts.capTestAt`,
`WholeLifts.capLiveAt_iff_tests`). The atom reached along a word is computed by a finite automaton
(`WholeLifts.exists_trmCodeProgram`), and the local test of a cap is a finite table on that atom and the two pieces at
its window (`WholeLifts.exists_capTestBProgram`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (IsFlatTreeState readAll)

local notation "NB" => natBitEncoding
local notation "BB" => boolBitEncoding

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {rd : R.PieceReaders V.base}

/-! ### The local tests of the caps on the original word -/

variable (rd) in
/-- **The Gram test of a cap at an atom**: the state of the cap of the pieces `b a` has a positive multiple of the
atom as its Gram. -/
def CapGramAt (k : W.Atom) (b a : Fin V.pieces) : Prop :=
  ∃ (hba : V.base a = R.dual (V.base b)) (a₀ : L.K), (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) ∧
    ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])

variable (rd) in
open Classical in
/-- **The local test of a cap** from the atom reached before it and the pieces at its two inputs: the cap returns to
the atom, with a positive Gram there. -/
def capTestB (o : Option W.Atom) (o₀ o₁ : Option (Fin V.pieces)) : Bool :=
  match o, o₀, o₁ with
  | some k, some b, some a => decide (W.trm rd k [b, a] = some k ∧ CapGramAt rd k b a)
  | _, _, _ => false

variable (rd) in
/-- **The local test of a cap at its positions `P` in the word `U₀`**: the atom reached along `U₀` up to the first
input of the cap, and the pieces of `U₀` at the inputs. -/
def capTestAt (e : W.Atom) (U₀ : List (Fin V.pieces)) (P : List ℕ) : Bool :=
  capTestB rd (W.trm rd e (U₀.take (P.headD 0))) ((P.filterMap fun q => U₀[q]?)[0]?)
    ((P.filterMap fun q => U₀[q]?)[1]?)

/-- The cap test of two pieces at an atom succeeds iff the atom is reached and the pieces are a dual pair there. -/
theorem capTestB_some_iff {o : Option W.Atom} {b a : Fin V.pieces} :
    capTestB rd o (some b) (some a) = true ↔
      ∃ k, o = some k ∧ W.trm rd k [b, a] = some k ∧ CapGramAt rd k b a := by
  cases o with
  | none => simp [capTestB]
  | some k => simp [capTestB]

/-- **A returning cap does not change the atom reached along a word.** -/
theorem trm_delete_cap {e k : W.Atom} {Lw Rw : List (Fin V.pieces)} {b a : Fin V.pieces}
    (hk : W.trm rd e Lw = some k) (hret : W.trm rd k [b, a] = some k) :
    W.trm rd e (Lw ++ [b, a] ++ Rw) = W.trm rd e (Lw ++ Rw) := by
  rw [List.append_assoc, trm_append_bind rd e Lw, trm_append_bind rd e Lw, hk]
  show W.trm rd k ([b, a] ++ Rw) = W.trm rd k Rw
  rw [trm_append_bind rd k [b, a] Rw, hret]
  rfl

/-- **CapLiveAt at a cap layer**, unfolded. -/
theorem capLiveAt_layer (e : W.Atom) {l r u₀ : List (Fin R.letters)} (X : Expr R.signature u₀ [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (U : List (Fin V.pieces)) (n : ℕ) :
    CapLiveAt rd e (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest) ℓ U (n + 1) ↔
      ∃ (Lw Rw : List (Fin V.pieces)) (b a : Fin V.pieces), U = Lw ++ [b, a] ++ Rw ∧ Lw.length = l.length ∧
        (∃ (hba : V.base a = R.dual (V.base b)) (k f f' : W.Atom) (a₀ : L.K),
          W.trm rd e Lw = some k ∧ W.trm rd k [b, a] = some k ∧
          W.trm rd e (Lw ++ [b, a] ++ Rw) = some f ∧ W.trm rd e (Lw ++ Rw) = some f' ∧
          (∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r) ∧
          ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
            a₀ • ocut R k.1 (oid laws [])) ∧
        CapLiveAt rd e rest ℓ.2.2 (Lw ++ Rw) n :=
  Iff.rfl

/-- Liveness at an atom of a cap layer at the root. -/
theorem capLiveAt_layer_zero (e : W.Atom) {l r u₀ : List (Fin R.letters)} (X : Expr R.signature u₀ [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest))
    (U : List (Fin V.pieces)) :
    CapLiveAt rd e (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) rest) ℓ U 0 ↔
      (W.trm rd e U).isSome :=
  Iff.rfl

/-- Liveness at an atom of the identity of the empty word. -/
theorem capLiveAt_id (e : W.Atom) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.id ([] : List (Fin R.letters))))
    (U : List (Fin V.pieces)) (n : ℕ) :
    CapLiveAt rd e (Expr.id ([] : List (Fin R.letters))) ℓ U n ↔ (W.trm rd e U).isSome := by
  cases n <;> exact Iff.rfl

/-- The two entries of `l` from position `m` on are `x` and `y` when `l` has `x` at `m` and `y` at
    `m + 1`. -/
theorem take_drop_two {α : Type} {l : List α} {m : ℕ} {x y : α} (hx : l[m]? = some x) (hy : l[m + 1]? = some y) :
    (l.drop m).take 2 = [x, y] := by
  apply List.ext_getElem?
  intro i
  rcases i with _ | _ | i
  · simpa [List.getElem?_take, List.getElem?_drop] using hx
  · simpa [List.getElem?_take, List.getElem?_drop] using hy
  · simp

/-- Entries before the removed position are unchanged. -/
theorem getElem?_take_append_drop_lt {α : Type} {l : List α} {m j : ℕ} (hm : m ≤ l.length) (hj : j < m) :
    (l.take m ++ l.drop (m + 2))[j]? = l[j]? := by
  rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take_of_lt hj]

/-- Removing the two entries at positions `m` and `m + 1` shifts the later entries down by two:
    entry `m + i` of the result is entry `m + i + 2` of `l`. -/
theorem getElem?_take_append_drop_ge {α : Type} {l : List α} {m i : ℕ} (hm : m ≤ l.length) :
    (l.take m ++ l.drop (m + 2))[m + i]? = l[m + i + 2]? := by
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_drop, List.length_take,
    Nat.min_eq_left hm]
  congr 1
  omega

/-- **The local tests of the caps, on the original word** (for Lemma 15.23): with `orig` the original positions
of the letters of the current word `U`, along which the atoms reached before every letter and at the end are those of
the original word `U₀`, the local tests of the first `n` caps pass exactly when `U₀` is live from `e` and every one of
these caps passes its local test at its positions in `U₀`. -/
theorem capLiveAt_iff_tests (e : W.Atom) (U₀ : List (Fin V.pieces)) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : R.CapsUse R.IsLetterCap c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) (U : List (Fin V.pieces)) (orig : List ℕ),
      n ≤ R.capCount c → U.map V.base = w → orig.map (fun q => U₀[q]?) = U.map some →
      (∀ j < orig.length, W.trm rd e (U₀.take (orig[j]?.getD 0)) = W.trm rd e (U.take j)) →
      W.trm rd e U₀ = W.trm rd e U →
      (CapLiveAt rd e c ℓ U n ↔ (W.trm rd e U₀).isSome ∧
        ∀ i < n, capTestAt rd e U₀ (((capVertices c ℓ orig)[i]?).elim [] CapVertex.positions) = true) := by
  induction hc with
  | done =>
    intro ℓ n U orig hn _ _ _ hend
    rw [capLiveAt_id, hend]
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simp
  | @cap l r k hk rest hPk _ ih =>
    intro ℓ n U orig hn hUw horig hinv hend
    cases n with
    | zero =>
      rw [capLiveAt_layer_zero, hend]
      simp
    | succ n =>
      have hn' : n ≤ R.capCount rest := by
        have : R.capCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) =
            R.capCount rest + 1 := rfl
        omega
      have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
        signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
      have hin2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
      -- the current word at the cap
      have hUw' : U.map V.base = l ++ ([R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] ++ r) := by
        rw [hUw, hin, List.append_assoc]
      obtain ⟨Lw, U₁, rfl, hLw, hU₁⟩ := List.map_eq_append_iff.mp hUw'
      obtain ⟨B, Rw, rfl, hB, hRw⟩ := List.map_eq_append_iff.mp hU₁
      obtain ⟨b, B₁, rfl, -, hB₁⟩ := List.map_eq_cons_iff.mp hB
      obtain ⟨a, B₂, rfl, -, hB₂⟩ := List.map_eq_cons_iff.mp hB₁
      obtain rfl : B₂ = [] := List.map_eq_nil_iff.mp hB₂
      have hlen : Lw.length = l.length := by rw [← hLw, List.length_map]
      -- the positions of the current word
      have hlo : orig.length = Lw.length + 2 + Rw.length := by
        have h := congrArg List.length horig
        simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
        omega
      obtain ⟨x, hx⟩ : ∃ x, orig[l.length]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨y, hy⟩ : ∃ y, orig[l.length + 1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hgx : U₀[x]? = some b := by
        have h := congrArg (fun L => L[l.length]?) horig
        simp only [List.getElem?_map, hx, Option.map_some] at h
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self] at h
        simpa using h
      have hgy : U₀[y]? = some a := by
        have h := congrArg (fun L => L[l.length + 1]?) horig
        simp only [List.getElem?_map, hy, Option.map_some] at h
        rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left] at h
        simpa using h
      -- the test of the first cap
      have hP0 : capTestAt rd e U₀ ((orig.drop l.length).take (R.signature.input k).length) =
          capTestB rd (W.trm rd e Lw) (some b) (some a) := by
        rw [hin2, take_drop_two hx hy]
        unfold capTestAt
        have h1 : W.trm rd e (U₀.take x) = W.trm rd e Lw := by
          have h := hinv l.length (by omega)
          rw [hx, Option.getD_some, ← hlen, List.take_left' rfl] at h
          exact h
        simp only [List.headD_cons, List.filterMap_cons, hgx, hgy, List.filterMap_nil]
        rw [h1]
        rfl
      -- the remaining positions
      have hml : l.length ≤ orig.length := by omega
      have horig' : (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)).map
          (fun q => U₀[q]?) = (Lw ++ Rw).map some := by
        rw [hin2, List.map_append, List.map_take, List.map_drop, horig, List.map_append, List.map_append,
          List.map_append, ← hlen, List.take_left' (by simp),
          show Lw.length + 2 = (Lw.map some ++ [b, a].map some).length by simp, ← List.append_assoc, List.drop_left]
      have hUw'' : (Lw ++ Rw).map V.base = l ++ [] ++ r := by
        rw [List.map_append, hLw, hRw, List.append_nil]
      -- the invariant passes a returning cap
      have hpass : ∀ k₀ : W.Atom, W.trm rd e Lw = some k₀ → W.trm rd k₀ [b, a] = some k₀ →
          (∀ j < (orig.take l.length ++ orig.drop (l.length + (R.signature.input k).length)).length,
            W.trm rd e (U₀.take ((orig.take l.length ++
              orig.drop (l.length + (R.signature.input k).length))[j]?.getD 0)) =
              W.trm rd e ((Lw ++ Rw).take j)) ∧
          W.trm rd e U₀ = W.trm rd e (Lw ++ Rw) := by
        intro k₀ hk₀ hret
        refine ⟨fun j hj => ?_, by rw [hend, ← List.append_assoc, trm_delete_cap hk₀ hret]⟩
        rw [hin2] at hj ⊢
        by_cases hj' : j < l.length
        · rw [getElem?_take_append_drop_lt hml hj', hinv j (by omega),
            List.take_append_of_le_length (show j ≤ Lw.length by omega),
            List.take_append_of_le_length (show j ≤ Lw.length by omega)]
        · obtain ⟨i, rfl⟩ : ∃ i, j = l.length + i := ⟨j - l.length, by omega⟩
          have hj2 : l.length + i + 2 < orig.length := by
            simp only [List.length_append, List.length_take, List.length_drop] at hj
            omega
          rw [getElem?_take_append_drop_ge hml, hinv (l.length + i + 2) hj2, ← hlen,
            show Lw.length + i + 2 = Lw.length + (2 + i) by omega, List.take_length_add_append,
            List.take_length_add_append, show 2 + i = [b, a].length + i from rfl, List.take_length_add_append,
            ← List.append_assoc, trm_delete_cap hk₀ hret]
      obtain ⟨labels, -, hcv⟩ := capVertices_cap_six k hk rest ℓ orig
      rw [hcv, capLiveAt_layer]
      constructor
      · rintro ⟨Lw', Rw', b', a', hU', hlen', ⟨hba, k₀, f, f', a₀, hk₀, hret, -, -, hpos, hgram⟩, hrest⟩
        rw [List.append_assoc] at hU'
        obtain ⟨rfl, hU''⟩ := List.append_inj hU' (by omega)
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hU''
        obtain ⟨rfl, rfl, rfl⟩ := hU''
        obtain ⟨hinv', hend'⟩ := hpass k₀ hk₀ hret
        have hlive := (ih ℓ.2.2 n _ _ hn' hUw'' horig' hinv' hend').mp hrest
        refine ⟨hlive.1, fun i hi => ?_⟩
        cases i with
        | zero =>
          show capTestAt rd e U₀ ((orig.drop l.length).take (R.signature.input k).length) = true
          rw [hP0, capTestB_some_iff]
          exact ⟨k₀, hk₀, hret, hba, a₀, hpos, hgram⟩
        | succ i =>
          rw [List.getElem?_cons_succ]
          exact hlive.2 i (by omega)
      · rintro ⟨hlive0, htests⟩
        have h0 := htests 0 (Nat.succ_pos n)
        change capTestAt rd e U₀ ((orig.drop l.length).take (R.signature.input k).length) = true at h0
        rw [hP0, capTestB_some_iff] at h0
        obtain ⟨k₀, hk₀, hret, hba, a₀, hpos, hgram⟩ := h0
        obtain ⟨hinv', hend'⟩ := hpass k₀ hk₀ hret
        have hrest := (ih ℓ.2.2 n _ _ hn' hUw'' horig' hinv' hend').mpr ⟨hlive0, fun i hi => by
          have h := htests (i + 1) (by omega)
          rwa [List.getElem?_cons_succ] at h⟩
        have hf : (W.trm rd e (Lw ++ [b, a] ++ Rw)).isSome := by
          rw [List.append_assoc, ← hend]
          exact hlive0
        have hf' : (W.trm rd e (Lw ++ Rw)).isSome := by
          rw [← hend']
          exact hlive0
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hf
        obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hf'
        exact ⟨Lw, Rw, b, a, (List.append_assoc _ _ _).symm, hlen, ⟨hba, k₀, f, f', a₀, hk₀, hret, hf, hf', hpos,
          hgram⟩, hrest⟩

/-! ### The local tests as programs -/

/-- **The atom reached along a word as a program** (Lemma 15.17): a finite automaton reading the word of pieces from
the atom `e`, its state the atom reached so far or the failure, returns the number of the state it ends in. -/
theorem exists_trmCodeProgram {p : ℕ} {base : Fin p → Fin R.letters} [Fintype W.Atom] (rd : R.PieceReaders base)
    (e : W.Atom) :
    ∃ prog : Program (List (Fin p)) (Fin (Fintype.card W.Atom + 1)) (listBitEncoding (finBitEncoding p))
        (finBitEncoding (Fintype.card W.Atom + 1)),
      ∀ U, prog.run U = trmCode W (W.trm rd e U) := by
  let n := Fintype.card W.Atom
  let client : Program (Fin (n + 1) × Fin p) (Fin (n + 1))
      (stepInputEncoding (finBitEncoding (n + 1)) (finBitEncoding p)) (finBitEncoding (n + 1)) :=
    ofFiniteDomain _ _ (trmStep rd)
  have hstate : IntermediateStateSizeBound (finBitEncoding (n + 1)) (finBitEncoding p) client.run
      (monomialMajorant (finBitEncodingUniformBound (n + 1)) 0) := by
    intro _ _ _ _ _
    rw [monomialMajorant_eval, pow_zero, mul_one]
    exact finBitEncoding_size_le_uniformBound _ _
  let fold := threadedListFold (finBitEncoding (n + 1)) (finBitEncoding p) client
    (finBitEncodingUniformBound (n + 1)) 0 hstate
  let start := (constant (listBitEncoding (finBitEncoding p)) (finBitEncoding (n + 1)) (trmCode W (some e))).fanout
    (Program.identity (listBitEncoding (finBitEncoding p)))
  refine ⟨fold.comp start, fun U => ?_⟩
  change U.foldl (fun s a => trmStep rd (s, a)) (trmCode W (some e)) = _
  have h := trmCode_foldl (W := W) (rd := rd) U (some e)
  calc U.foldl (fun s a => trmStep rd (s, a)) (trmCode W (some e))
      = trmCode W ((trmCode W).symm (U.foldl (fun s a => trmStep rd (s, a)) (trmCode W (some e)))) :=
        (Equiv.apply_symm_apply _ _).symm
    _ = trmCode W (W.trm rd e U) := congrArg (trmCode W) h

/-- **The local test of a cap as a program**: from programs printing the word before the cap and the window, the atom
reached along the word by the automaton, the two pieces of the window, and a finite table. -/
theorem exists_capTestBProgram [Fintype W.Atom] (e : W.Atom) {X : Type} {I : BitEncoding X}
    (lp wp : Program X (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces))) :
    ∃ prog : Program X Bool I BB, ∀ x,
      prog.run x = capTestB rd (W.trm rd e (lp.run x)) ((wp.run x)[0]?) ((wp.run x)[1]?) := by
  classical
  obtain ⟨tc, htc⟩ := exists_trmCodeProgram (W := W) rd e
  let FP := finBitEncoding V.pieces
  let sel0 : Program X (Option (Fin V.pieces)) I (optionBitEncoding FP) :=
    (selectOptionalFramedList FP).comp ((constant I NB 0).fanout wp)
  let sel1 : Program X (Option (Fin V.pieces)) I (optionBitEncoding FP) :=
    (selectOptionalFramedList FP).comp ((constant I NB 1).fanout wp)
  let table := ofFiniteDomain (prodBitEncoding (finBitEncoding (Fintype.card W.Atom + 1))
      (prodBitEncoding (optionBitEncoding FP) (optionBitEncoding FP))) BB
    (fun z : Fin (Fintype.card W.Atom + 1) × (Option (Fin V.pieces) × Option (Fin V.pieces)) =>
      capTestB rd ((trmCode W).symm z.1) z.2.1 z.2.2)
  refine ⟨table.comp ((tc.comp lp).fanout (sel0.fanout sel1)), fun x => ?_⟩
  change capTestB rd ((trmCode W).symm (tc.run (lp.run x))) ((selectOptionalFramedList FP).run (0, wp.run x))
    ((selectOptionalFramedList FP).run (1, wp.run x)) = _
  rw [htc, Equiv.symm_apply_apply, selectOptionalFramedList_run, selectOptionalFramedList_run]

end WholeLifts

/-! ### The labels of the layers in the codes -/

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d)

/-- **The codes of a cap layer**: the six labels of the layer, then the codes of the rest. -/
theorem encode_capLayer_eq {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hk : R.signature.output k = [])
    (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)) :
    Expr.encode code hr _ ℓ = code ℓ.1 :: code ℓ.2.1.1 :: code ℓ.2.1.2.1.1 :: code ℓ.2.1.2.1.2.1 ::
      code (R.topLabel _ ℓ.2.1.2.1.2.2) :: code ℓ.2.1.2.2 :: Expr.encode code hr rest ℓ.2.2 := by
  have hX : ∀ (v : List (Fin R.letters)) (h : R.signature.output k = v)
      (ℓX : Expr.Labels R.Perms R.readerCount (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v)),
      Expr.encode code hr (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) ℓX =
        [code (R.topLabel _ ℓX)] := by
    intro v h ℓX
    subst h
    rfl
  have h1 := hX [] hk ℓ.2.1.2.1.2.2
  show code ℓ.1 :: ((code ℓ.2.1.1 :: ((code ℓ.2.1.2.1.1 :: ([code ℓ.2.1.2.1.2.1] ++
      Expr.encode code hr (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2)) ++
      [code ℓ.2.1.2.2])) ++ Expr.encode code hr rest ℓ.2.2) = _
  rw [h1]
  rfl

/-- **The labels of the first `n` layers and the top label after them are `1`, in the codes**: the first `6 n + 1`
codes of the cap system are `code 1`. -/
theorem layersOne_iff_codes {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ), n ≤ R.capCount c →
      (R.LayersOne c ℓ n ↔ ∀ i < 6 * n + 1, (Expr.encode code hr c ℓ).getD i (code 1) = code 1) := by
  have hzero : ∀ {u : List (Fin R.letters)} (e : Expr R.signature u []) (ℓ : Expr.Labels R.Perms R.readerCount e),
      (R.topLabel e ℓ = 1 ↔ ∀ i < 6 * 0 + 1, (Expr.encode code hr e ℓ).getD i (code 1) = code 1) := by
    intro u e ℓ
    constructor
    · intro h i hi
      obtain rfl : i = 0 := by omega
      rw [R.encode_getD_zero code hr, h]
    · intro h
      have h0 := h 0 (by omega)
      rw [R.encode_getD_zero code hr] at h0
      exact code.injective h0
  induction hc with
  | done =>
    intro ℓ n hn
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    exact hzero _ ℓ
  | @cap l r k hk rest _ ih =>
    intro ℓ n hn
    cases n with
    | zero => exact hzero _ ℓ
    | succ n =>
      have hn' : n ≤ R.capCount rest := by
        have : R.capCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
            (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) =
            R.capCount rest + 1 := rfl
        omega
      show (ℓ.1 = 1 ∧ ℓ.2.1.1 = 1 ∧ ℓ.2.1.2.1.1 = 1 ∧ ℓ.2.1.2.1.2.1 = 1 ∧
          R.topLabel _ ℓ.2.1.2.1.2.2 = 1 ∧ ℓ.2.1.2.2 = 1 ∧ R.LayersOne rest ℓ.2.2 n) ↔ _
      rw [ih ℓ.2.2 n hn', encode_capLayer_eq code hr k hk rest ℓ]
      constructor
      · rintro ⟨e1, e2, e3, e4, e5, e6, hrest⟩ i hi
        rcases i with _ | _ | _ | _ | _ | _ | i
        · exact congrArg code e1
        · exact congrArg code e2
        · exact congrArg code e3
        · exact congrArg code e4
        · exact congrArg code e5
        · exact congrArg code e6
        · exact hrest i (by omega)
      · intro h
        exact ⟨code.injective (h 0 (by omega)), code.injective (h 1 (by omega)), code.injective (h 2 (by omega)),
          code.injective (h 3 (by omega)), code.injective (h 4 (by omega)), code.injective (h 5 (by omega)),
          fun i hi => h (i + 6) (by omega)⟩

end Labels

end RecordDatum

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- **The label test of a prefix** on the cap index, the token word and the codes of the labels: the second code is
`one` (the root of the tree state), and so are the `6 n + 1` codes from the codes of the cap system on (the labels of
the first `n` layers and the top label after them). -/
def labelsProgram {d : ℕ} (one : Fin d) : Program (ℕ × (List ExprToken × List (Fin d))) Bool
    (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) BB :=
  let FD := finBitEncoding d
  let RowD := listBitEncoding FD
  let I := prodBitEncoding NB (prodBitEncoding TKL RowD)
  let nP : Program (ℕ × (List ExprToken × List (Fin d))) ℕ I NB := projectFirst NB _
  let toksP := (projectFirst TKL RowD).comp (projectSecond NB (prodBitEncoding TKL RowD))
  let csP := (projectSecond TKL RowD).comp (projectSecond NB (prodBitEncoding TKL RowD))
  let isOne := ofFiniteDomain FD BB fun c => decide (c = one)
  let top := isOne.comp ((selectFramedListGetD FD one).comp ((constant I NB 1).fanout csP))
  let start := subtractSucc.comp (((lengthFramedList FD).comp csP).fanout
    (multiplication.comp ((constant I NB 6).fanout (capStepsTokProgram.comp toksP))))
  let count := addOne.comp ((multiplication.comp ((constant I NB 6).fanout nP)).fanout (constant I NB 0))
  let layers := allBoolFramedListProgram.comp ((mapFramedList isOne).comp ((takeFramedList FD).comp
    (count.fanout ((dropVariableFramedList FD).comp (start.fanout csP)))))
  andBoolProgram.comp (top.fanout layers)

/-- The labels program decodes the labels from the codes. -/
theorem labelsProgram_run {d : ℕ} (one : Fin d) (n : ℕ) (toks : List ExprToken) (cs : List (Fin d)) :
    (labelsProgram one).run (n, (toks, cs)) =
      (decide (cs[1]?.getD one = one) &&
        ((cs.drop (cs.length - (6 * capStepsTokProgram.run toks + 1))).take (6 * n + 1)).all
          fun c => decide (c = one)) := by
  have h : (labelsProgram one).run (n, (toks, cs)) = (decide (cs[1]?.getD one = one) &&
      allBoolFramedListProgram.run
        (((cs.drop (cs.length - (6 * capStepsTokProgram.run toks + 1))).take (6 * n + 1)).map
          fun c => decide (c = one))) := by
    simp only [labelsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, selectFramedListGetD_run, lengthFramedList_run, multiplication_run, subtractSucc_run,
      addOne_run, takeFramedList_run, dropVariableFramedList_run, mapFramedList_run, andBoolProgram_run,
      Nat.add_zero]
    rfl
  rw [h, ProductValues.allBool_map]

namespace RecordDatum

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d)

/-- **The label test of a prefix decides the labels**: on `m ; c` with `c` a cap system, `n` at most its number of
caps, the label test is true exactly when the top label of `m` is `1` and so are the labels of the first `n` layers
and the top label after them. -/
theorem labelsProgram_iff {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (n : ℕ) (hn : n ≤ R.capCount c) :
    (labelsProgram (code 1)).run (n, ((Expr.comp m c).tokens, Expr.encode code hr _ ℓ)) = true ↔
      R.topLabel m ℓ.2.1 = 1 ∧ R.LayersOne c ℓ.2.2 n := by
  rw [labelsProgram_run, capStepsTokProgram_run R m hc, Bool.and_eq_true, decide_eq_true_eq]
  have hlen : (Expr.encode code hr (Expr.comp m c) ℓ).length = 1 + Expr.arity m + (6 * R.capCount c + 1) := by
    rw [Expr.length_encode, ← R.arity_capSystem hc]
    simp only [Expr.arity]
  rw [hlen, show 1 + Expr.arity m + (6 * R.capCount c + 1) - (6 * R.capCount c + 1) = 1 + Expr.arity m by omega,
    all_take_drop_iff (Expr.encode code hr (Expr.comp m c) ℓ) (1 + Expr.arity m) (6 * n + 1) (code 1)
      (by rw [hlen]; omega), R.layersOne_iff_codes code hr hc ℓ.2.2 n hn]
  have htop : (Expr.encode code hr (Expr.comp m c) ℓ)[1]?.getD (code 1) = code (R.topLabel m ℓ.2.1) := by
    have h1 := R.encode_comp_getD_succ code hr m c ℓ 0 (code 1)
    rw [List.getD_append (Expr.encode code hr m ℓ.2.1) (Expr.encode code hr c ℓ.2.2) (code 1) 0
      (by rw [Expr.length_encode]; exact R.arity_pos m), R.encode_getD_zero code hr] at h1
    rw [← List.getD_eq_getElem?_getD]
    exact h1
  rw [htop, code.injective.eq_iff]
  refine and_congr Iff.rfl (forall₂_congr fun i _ => ?_)
  rw [decide_eq_true_eq, R.encode_comp_getD_shift code hr m c ℓ]

end Labels

/-! ### The zero state along the spine -/

section ZeroSpine

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The next spine state of the zero state is zero. -/
theorem spineNext_zero_state {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) : R.spineNext laws m rest ℓ 0 = 0 := by
  unfold spineNext
  split_ifs
  · exact Matrix.mulVec_zero _
  · rfl

/-- **The zero state stays zero along the spine.** -/
theorem not_spineNZ_zero : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ), ¬ R.spineNZ laws c ℓ 0 n
  | _, _, c, ℓ, 0 => fun h => ((spineNZ_zero laws c ℓ 0).mp h) rfl
  | _, _, .comp m rest, ℓ, n + 1 => fun h => by
      have h' : R.spineNZ laws rest ℓ.2.2 (R.spineNext laws m rest ℓ 0) n := h
      rw [spineNext_zero_state] at h'
      exact not_spineNZ_zero rest ℓ.2.2 n h'
  | _, _, .coupon _, _, _ + 1 => fun h => h
  | _, _, .id _, _, _ + 1 => fun h => h
  | _, _, .read _, _, _ + 1 => fun h => h
  | _, _, .tensor _ _, _, _ + 1 => fun h => h

/-- **A nonzero state of the spine has a nonzero state after its first layer.** -/
theorem spineNZ_one_of_succ {u v w : List (Fin R.letters)} (m : Expr R.signature u v) (rest : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m rest)) (x : R.Reg × WordIdx R.letterDim u → L.K) (n : ℕ)
    (h : R.spineNZ laws (Expr.comp m rest) ℓ x (n + 1)) : R.spineNZ laws (Expr.comp m rest) ℓ x 1 := by
  show R.spineNZ laws rest ℓ.2.2 (R.spineNext laws m rest ℓ x) 0
  rw [spineNZ_zero]
  intro h0
  have h' : R.spineNZ laws rest ℓ.2.2 (R.spineNext laws m rest ℓ x) n := h
  rw [h0] at h'
  exact not_spineNZ_zero laws rest ℓ.2.2 n h'

end ZeroSpine

end RecordDatum

/-! ### Lists of indices -/

/-- Taking commutes with indexed maps. -/
theorem take_mapIdx {α β : Type} (f : ℕ → α → β) (l : List α) (n : ℕ) :
    (l.mapIdx f).take n = (l.take n).mapIdx f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_take, List.getElem_mapIdx]

/-- The first components of the indexed pairs of a list are its positions. -/
theorem map_fst_mapIdx_pair {α : Type} (l : List α) :
    (l.mapIdx fun i x => (i, x)).map Prod.fst = List.range l.length := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_mapIdx]

/-- **The indices of a printed list below `n`**: `0, …, n - 1` cut at the length of the list. -/
def idxListProgram {X Y : Type} {XB : BitEncoding X} {YB : BitEncoding Y}
    (cp : Program X (List Y) XB (listBitEncoding YB)) :
    Program (ℕ × X) (List ℕ) (prodBitEncoding NB XB) (listBitEncoding NB) :=
  (takeFramedList NB).comp ((projectFirst NB XB).fanout ((mapFramedList (projectFirst NB YB)).comp
    ((enumerateFramedList YB).comp (cp.comp (projectSecond NB XB)))))

/-- The index-list program computes the list of indices. -/
theorem idxListProgram_run {X Y : Type} {XB : BitEncoding X} {YB : BitEncoding Y}
    (cp : Program X (List Y) XB (listBitEncoding YB)) (n : ℕ) (x : X) :
    (idxListProgram cp).run (n, x) = (List.range (cp.run x).length).take n := by
  simp only [idxListProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    takeFramedList_run, mapFramedList_run, enumerateFramedList_run]
  congr 1
  rw [← map_fst_mapIdx_pair]
  rfl

/-- **A test at every listed index**, the index paired with the input. -/
def allAtProgram {X : Type} {XB : BitEncoding X}
    (idxs : Program (ℕ × X) (List ℕ) (prodBitEncoding NB XB) (listBitEncoding NB))
    (test : Program (ℕ × X) Bool (prodBitEncoding NB XB) BB) : Program (ℕ × X) Bool (prodBitEncoding NB XB) BB :=
  allBoolFramedListProgram.comp ((mapFramedList test).comp ((attachRetainedToFramedList NB XB).comp
    (idxs.fanout (projectSecond NB XB))))

/-- The all-at program tests a predicate at every index. -/
theorem allAtProgram_run {X : Type} {XB : BitEncoding X}
    (idxs : Program (ℕ × X) (List ℕ) (prodBitEncoding NB XB) (listBitEncoding NB))
    (test : Program (ℕ × X) Bool (prodBitEncoding NB XB) BB) (n : ℕ) (x : X) :
    (allAtProgram idxs test).run (n, x) = (idxs.run (n, x)).all fun j => test.run (j, x) := by
  simp only [allAtProgram, Program.comp_run, Program.fanout_run, projectSecond_run, attachRetainedToFramedList_run,
    mapFramedList_run, List.map_map, ProductValues.allBool_map]
  rfl

/-- **A dispatch on a number**: the program of the number when it is listed, `false` otherwise. -/
def dispatchProgram {X : Type} {I : BitEncoding X} (progs : ℕ → Program X Bool I BB) :
    List ℕ → Program (X × ℕ) Bool (prodBitEncoding I NB) BB
  | [] => constant _ BB false
  | j :: rest => (selectByBool BB).comp ((equal.comp ((projectSecond I NB).fanout (constant _ NB j))).fanout
      (((progs j).comp (projectFirst I NB)).fanout (dispatchProgram progs rest)))

/-- The dispatch program runs the program selected by the index. -/
theorem dispatchProgram_run {X : Type} {I : BitEncoding X} (progs : ℕ → Program X Bool I BB) (x : X) (m : ℕ) :
    ∀ l : List ℕ, m ∈ l → (dispatchProgram progs l).run (x, m) = (progs m).run x
  | [], hm => absurd hm List.not_mem_nil
  | j :: rest, hm => by
    by_cases hj : m = j
    · subst hj
      simp [dispatchProgram, selectByBool_run, equal_run]
    · have ih := dispatchProgram_run progs x m rest ((List.mem_cons.mp hm).resolve_left hj)
      simp [dispatchProgram, selectByBool_run, equal_run, hj, ih]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The prefix test at an atom at `R⁺` -/

/-- The letter caps of `R` are letter caps of `R⁺`. -/
theorem isLetterCap_wembCoupon {k : Fin R.signature.coupons} (hk : R.IsLetterCap k) :
    (R.adjoinWire W).IsLetterCap (wembCoupon W k) := by
  unfold IsLetterCap at hk ⊢
  have h1 : ¬ k.val < R.coupons := by omega
  have h2 : ¬ k.val < R.coupons + R.letters := by omega
  unfold wembCoupon
  rw [dite_eq_right h1, dite_eq_right h2]
  show R.coupons + (R.letters + 2) ≤ k.val + 4
  omega

/-- **The word printer at `R⁺`**: on the images of the shaped inputs of `R`, from the token word and the codes of the
labels, the pieces that `wembSel` reads on the tree part. -/
theorem exists_wordPrinter_wemb (laws : R.Laws) (P : Fin R.signature.coupons → Prop) {d p : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin p) :
    ∃ wd : Program (ℕ × (List ExprToken × List (Fin d))) (List (Fin p))
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))))
        (listBitEncoding (finBitEncoding p)),
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (j : ℕ),
          wd.run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
            wembSel W (R.pieceOfTable pieceAt) (readAll t) ℓ.2.1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · refine ⟨constant _ _ [], fun _ _ _ _ _ => ?_⟩
    rw [constant_run]
    exact (list_fin_zero _).symm
  obtain ⟨Tw, Mt, tb, X, M, tbX, pk, pv, hTw, hT, hinT, hout, hact, hin, hpt⟩ := exists_printerTables W code pieceAt
  let selP := wembSelProgram (R := R) X hT pk pv d
  let wdP := (mapFramedList (TreePrint.toFinProgram p hp0)).comp selP
  have hrun : ∀ x, wdP.run x = (selP.run x).map (TreePrint.toFinVal p hp0) := by
    intro x
    simp only [wdP, Program.comp_run, mapFramedList_run, toFinProgram_run_eq]
  refine ⟨wdP, ?_⟩
  intro w t c hdom ℓ j
  apply printer_input_wemb W laws P hdom ℓ
    (fun E ℓ' => wdP.run (j, (E.tokens, Expr.encode code hr E ℓ')) =
      treePartSel (wembSel W (R.pieceOfTable pieceAt)) E ℓ')
  intro w₀ t₀ c₀ ht₀ hc₀ _ _ ℓ₀
  rw [hrun, wembSelProgram_run]
  rw [selRProgram_wemb W X hT pk pv code hr hout hact hin pieceAt hpt ht₀ c₀ ℓ₀, map_toFinVal_val]
  erw [treePartSel_comp (wembSel W (R.pieceOfTable pieceAt))]
  rw [wembLabels_comp]

namespace WholeLifts

/-- **The data of the prefix test at an atom `e`** at `R⁺` (Theorems 15.20 and 15.22 and Lemma 15.23), on the domain
`WembDom`: a reading at `e` with its prefix laws, faithful on the neutral states; the tree blocks and the cap blocks
of every input with their printers; the zero test of the tree state at `e` (Theorem 15.20); for a tree nonzero at `e`,
the reading of its state as the product of its marginals, the local
tests from a nonzero state of the spine, and the data of the caps from the local tests; and, on the inputs where the
zero test is consulted, the inputs of the zero test of the pair cut after `n` caps at a member of a phase action of
the shared data with a diagram system (Lemma 15.17: the fibre at the component of `e`). -/
structure AtomPrefixData (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
    {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
    {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)}
    {rd : (R.adjoinWire W).PieceReaders V.base} (Ch : Wh.LocalCharts rd)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces) (e : Wh.Atom)
    (z : (R.adjoinWire W).Reg → L.K) where
  op : ∀ U : List (Fin V.pieces), (R.adjoinWire W).OMap [] (Wh.wword (U.map Ch.ty)) →
    Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ
  hop : PrefixReading Ch e op
  hfaith : ∀ (U : List (Fin V.pieces)) (x : (R.adjoinWire W).OMap [] (Wh.wword (U.map Ch.ty))),
    Wh.NeutralAt e (U := []) x → (op U x = 0 ↔ x = 0)
  treeB : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w),
    Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (readAll t) → List (Fin V.blockCount × List ℕ)
  capB : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []),
    Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c) → ℕ → Fin V.blockCount
  trProgram : Program (List ExprToken × List (Fin d)) (List (Fin V.blockCount × List ℕ))
    (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))) (listBitEncoding (blockBits V.blockCount))
  cpP : Program (List ExprToken × List (Fin d)) (List (Fin V.blockCount × List ℕ))
    (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))) (listBitEncoding (blockBits V.blockCount))
  htrP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
      trProgram.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) = treeB t ℓ.2.1
  hcpP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
      cpP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) =
        (capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y => (capB t c ℓ i, y.positions)
  tzP : Program (List ExprToken × List (Fin d)) Bool (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
    boolBitEncoding
  htzP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
      (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).topLabel c ℓ.2.2 = 1 →
      (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
      (tzP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) = true ↔
        ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1)
  h17 : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
      (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      ∃ (hU₀ : (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map
          V.base = w)
        (x₀ : (R.adjoinWire W).OMap [] (Wh.wword ((treeSel (R.adjoinWire W).slotAct
          ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map Ch.ty))) (c₀ : L.K),
        Wh.NeutralAt e (U := []) x₀ ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r) ∧
        ocut (R.adjoinWire W) e.1 (ocast (R.adjoinWire W) hU₀.symm hU₀.symm
            (ocomp (adjoinWire_laws laws hWl) (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl) (readAll t)
              ℓ.2.1) (oadj (adjoinWire_laws laws hWl) (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl)
                (readAll t) ℓ.2.1)))) =
          c₀ • ocut (R.adjoinWire W) e.1 (Wh.act Ch (treeSel (R.adjoinWire W).slotAct
            ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) x₀) ∧
        op (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) x₀ =
          Matrix.vecMulVec
            (V.blockVec (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
              (productValueC V.blockCoeff (treeB t ℓ.2.1)) [] (List.range w.length)
              (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))
            (Star.star (V.blockVec (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa)
                (readAll t) ℓ.2.1)
              (productValueC V.blockCoeff (treeB t ℓ.2.1)) [] (List.range w.length)
              (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)))
  hliveOf : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
      (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) (n + 1)) →
      CapLiveAt rd e c ℓ.2.2
        (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
        n
  hchainOf : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      CapLiveAt rd e c ℓ.2.2
        (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
        n →
      CapChainAt Ch e op (capB t c ℓ) c ℓ.2.2
        (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n
  act : PhaseAction V
  mem : PhaseComp act
  dsys : mem.DiagramSystem
  A : Fin V.blockCount → Prop
  hA : ∀ k, A k → mem.DiagramBlock dsys k
  hvalid : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
      (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      ∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
        Overlap.OverlapValid (V.blockSpinors coeff)
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1,
            (treeB t ℓ.2.1, (capVertices c ℓ.2.2 (List.range w.length)).mapIdx
              fun i y => (capB t c ℓ i, y.positions)))
  hliveWord : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
      (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      (R.adjoinWire W).LayersOne c ℓ.2.2 n →
      CapLiveAt rd e c ℓ.2.2
        (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
        n →
      mem.LiveWord (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
  hblocksA : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
      (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
      (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
        ((R.adjoinWire W).cutStart e.1 s) 1) →
      (R.adjoinWire W).LayersOne c ℓ.2.2 n →
      CapLiveAt rd e c ℓ.2.2
        (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n →
      ∀ b ∈ treeB t ℓ.2.1 ++ ((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx
        (fun i y => (capB t c ℓ i, y.positions)), A b.1
  hzC : (R.adjoinWire W).IsCentral z
  hzs : (R.adjoinWire W).star z = z
  hzz : (R.adjoinWire W).prod z z = z
  hez : (R.adjoinWire W).prod e.1 z = e.1
  hfix : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
    (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
    ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c))
      (hU : (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map
        V.base = w),
      ocomp (adjoinWire_laws laws hWl) (readerWord (adjoinWire_laws laws hWl) rd
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))
        (ocast (R.adjoinWire W) rfl hU.symm (ocut (R.adjoinWire W) z
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl) (readAll t) ℓ.2.1))) =
      ocast (R.adjoinWire W) rfl hU.symm (ocut (R.adjoinWire W) z
        (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl) (readAll t) ℓ.2.1))

variable (laws : R.Laws) (hWl : W.Laws) (P : Fin R.signature.coupons → Prop)
  {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)}
  {rd : (R.adjoinWire W).PieceReaders V.base} (hW : Wh.Laws) {Ch : Wh.LocalCharts rd} (hC : Ch.Laws)
  (hRd : Wh.ReaderLaws rd)
  (hrb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hWl) (rd a))
  (hri : ∀ a, ocomp (adjoinWire_laws laws hWl) (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj (adjoinWire_laws laws hWl) (rd a) = rd a) (snake : (R.adjoinWire W).Snake)
  (hb : (R.adjoinWire W).StandardBends) (hp : (R.adjoinWire W).PivotalBends')
  (hlsupp : ∀ (a : Fin V.pieces) (e : Wh.Atom), Wh.reach rd a e ≠ none →
    (R.adjoinWire W).prod e.1 (Ch.leftSupp a) = e.1)
  (hT : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

include hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf in
/-- **The prefix test at one atom as a program** (for Lemma 15.23): on the domain, from the
cap index, the token word and the codes of the labels, the label tests, the zero test of the tree state at the atom,
the local tests of the caps with their original left prefixes, and the zero test of the printed pair cut after the
caps decide whether the state of the spine at the next depth started at the cut by the atom does not vanish. -/
theorem exists_atomTestProgram [Fintype Wh.Atom] (hPcap : ∀ k, P k → R.IsLetterCap k) (ha : V.BlockCoeffAlgebraic)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin V.pieces)
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
    (hpa : ∀ b o, pa (wemb b) o = pieceAt b o) (e : Wh.Atom)
    (D : AtomPrefixData W laws hWl P Ch code hr pa e z) :
    ∃ test : Program (ℕ × (List ExprToken × List (Fin d))) Bool
        (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) BB,
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
          n ≤ (R.adjoinWire W).capCount c → (R.adjoinWire W).topLabel _ ℓ = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 →
            (test.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) = true ↔
              ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
                ((R.adjoinWire W).cutStart e.1 s) (n + 1)) := by
  classical
  obtain ⟨wd, hwd⟩ := exists_wordPrinter_wemb W laws P code hr pieceAt
  obtain ⟨lp, hlp⟩ := exists_leftPrinter_wemb W laws P code hr pieceAt
  obtain ⟨wp, hwp⟩ := exists_windowPrinter_wemb W laws P code hr pieceAt
  obtain ⟨trmP, htrmP⟩ := exists_trmProgram (W := Wh) (rd := rd) e
  obtain ⟨capT, hcapT⟩ := exists_capTestBProgram (W := Wh) (rd := rd) e lp wp
  obtain ⟨zt, hzt⟩ := D.mem.exists_zeroTestProgram D.dsys ha D.A D.hA
  let IX := prodBitEncoding TKL (listBitEncoding (finBitEncoding d))
  let xP : Program (ℕ × (List ExprToken × List (Fin d))) (List ExprToken × List (Fin d)) (prodBitEncoding NB IX) IX :=
    projectSecond NB IX
  let nP : Program (ℕ × (List ExprToken × List (Fin d))) ℕ (prodBitEncoding NB IX) NB := projectFirst NB IX
  let liveP : Program (ℕ × (List ExprToken × List (Fin d))) Bool (prodBitEncoding NB IX) BB :=
    andBoolProgram.comp ((trmP.comp wd).fanout (allAtProgram (idxListProgram D.cpP) capT))
  let rawP : Program (ℕ × (List ExprToken × List (Fin d))) (Overlap.RawProductPair V.pieceAlphabet V.blockCount)
      (prodBitEncoding NB IX) (Overlap.rawProductPairBits V.pieceAlphabet V.blockCount) :=
    wd.fanout ((D.trProgram.comp xP).fanout (D.cpP.comp xP))
  let ztP : Program (ℕ × (List ExprToken × List (Fin d))) Bool (prodBitEncoding NB IX) BB := zt.comp (rawP.fanout nP)
  refine ⟨andBoolProgram.comp ((labelsProgram (code 1)).fanout (andBoolProgram.comp ((D.tzP.comp xP).fanout
    (andBoolProgram.comp (liveP.fanout ztP))))), ?_⟩
  intro w t c hdom ℓ n hn htop hlast
  obtain ⟨-, hcs, hnat, hcapU⟩ := shapes_of_wembDom W laws hWl (Q := (R.adjoinWire W).IsLetterCap)
    (fun k hk => isLetterCap_wembCoupon W (hPcap k hk)) hdom
  have hsel : wembSel W (R.pieceOfTable pieceAt) (readAll t) ℓ.2.1 =
      treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1 :=
    (treeSel_pieceOfTable_eq_wembSel W pa pieceAt hpa hdom ℓ.2.1).symm
  have hwdx : ∀ j, wd.run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
      treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1 :=
    fun j => (hwd t c hdom ℓ j).trans hsel
  -- the cap tests at the original positions
  have hcapx : ∀ j, capT.run (j, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
      capTestAt rd e (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
        (((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions) := by
    intro j
    rw [hcapT, hlp t c hdom ℓ j, hwp t c hdom ℓ j]
    erw [leftOfSel_comp (wembSel W (R.pieceOfTable pieceAt))]
    rw [hsel]
    rfl
  have hidx : (idxListProgram D.cpP).run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
      List.range n := by
    rw [idxListProgram_run, D.hcpP t c hdom ℓ, List.length_mapIdx,
      (R.adjoinWire W).length_capVertices_capSystem hcs, List.take_range, Nat.min_eq_left hn]
  have hlive : liveP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) = true ↔
      (Wh.trm rd e (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t)
        ℓ.2.1)).isSome ∧ ∀ j < n, capTestAt rd e (treeSel (R.adjoinWire W).slotAct
          ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
          (((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions) = true := by
    show (trmP.run (wd.run _) && (allAtProgram (idxListProgram D.cpP) capT).run _) = true ↔ _
    rw [allAtProgram_run, hidx, hwdx, htrmP, Bool.and_eq_true, List.all_eq_true]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    rw [List.mem_range, hcapx j]
  -- the zero test on the pair cut after the caps
  have hraw : rawP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) =
      (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1,
        (D.treeB t ℓ.2.1, (capVertices c ℓ.2.2 (List.range w.length)).mapIdx
          fun i y => (D.capB t c ℓ i, y.positions))) := by
    show (wd.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)),
      (D.trProgram.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ),
        D.cpP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ))) = _
    rw [hwdx, D.htrP t c hdom ℓ, D.hcpP t c hdom ℓ]
  have hrun : (andBoolProgram.comp ((labelsProgram (code 1)).fanout (andBoolProgram.comp ((D.tzP.comp xP).fanout
      (andBoolProgram.comp (liveP.fanout ztP)))))).run (n, ((Expr.comp (readAll t) c).tokens,
        Expr.encode code hr _ ℓ)) =
      ((labelsProgram (code 1)).run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) &&
        (D.tzP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) &&
          (liveP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)) &&
            zt.run (rawP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)), n)))) := rfl
  rw [hrun, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    labelsProgram_iff (R := R.adjoinWire W) code hr (readAll t) hcs ℓ n hn]
  -- the labels fail: neither side holds
  by_cases hlab : (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 ∧ (R.adjoinWire W).LayersOne c ℓ.2.2 n
  swap
  · constructor
    · rintro ⟨hl, -⟩
      exact absurd hl hlab
    · rintro ⟨s, hs⟩
      exact absurd (layersOne_of_spineNZ hcs hnat (readAll t) ℓ n htop hlast _ hs) hlab
  obtain ⟨htm, hones⟩ := hlab
  have htc : (R.adjoinWire W).topLabel c ℓ.2.2 = 1 := topLabel_of_layersOne hcs ℓ.2.2 n hones
  rw [D.htzP t c hdom ℓ htop htc htm]
  -- the tree vanishes at the atom: neither side holds
  by_cases htree : ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
      ((R.adjoinWire W).cutStart e.1 s) 1
  swap
  · constructor
    · rintro ⟨-, htz, -⟩
      exact absurd htz htree
    · rintro ⟨s, hs⟩
      exact absurd ⟨s, spineNZ_one_of_succ (adjoinWire_laws laws hWl) (readAll t) c ℓ _ n hs⟩ htree
  -- otherwise, the prefix test at the atom
  obtain ⟨hU₀, x₀, c₀, hx₀, hc₀, hD₀, hread₀⟩ := D.h17 t c hdom ℓ htm htree
  have hiff := atomPrefix_iff hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf D.hzC D.hzs D.hzz D.hez D.hop
    D.hfaith hcapU hnat ℓ htop n hn hlast (D.treeB t ℓ.2.1) _ hU₀ x₀ c₀ hx₀ hc₀ hD₀ hread₀ (D.capB t c ℓ)
    (D.hliveOf t c hdom ℓ n htop hlast htree) (D.hchainOf t c hdom ℓ n htree) (D.hfix t c hdom ℓ hU₀)
  rw [hiff, hlive]
  have hlen0 : (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t)
      ℓ.2.1).length = w.length := by
    have h' := congrArg List.length hU₀
    rwa [List.length_map] at h'
  have hcapLive := capLiveAt_iff_tests (rd := rd) e
    (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) hcapU ℓ.2.2 n
    (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1)
    (List.range w.length) hn hU₀ (by rw [← hlen0]; exact map_getElem?_range _)
    (fun j hj => by
      rw [List.length_range] at hj
      rw [List.getElem?_range hj, Option.getD_some]) rfl
  rw [← hcapLive]
  have hztiff : CapLiveAt rd e c ℓ.2.2 (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa)
      (readAll t) ℓ.2.1) n →
      (zt.run (rawP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)), n) = true ↔
        ∃ x : Overlap.Assignment (S := V.pieceAlphabet)
            (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1),
          blockPartialOverlapC V.blockCoeff
            ((treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1,
              (D.treeB t ℓ.2.1, ((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx
                fun i y => (D.capB t c ℓ i, y.positions))) :
              Overlap.RawProductPair V.pieceAlphabet V.blockCount) x ≠ 0) := by
    intro hlv
    have hb : ∀ b ∈ (rawP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ))).2.1 ++
        (rawP.run (n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ))).2.2.take n, D.A b.1 := by
      rw [hraw]
      show ∀ b ∈ D.treeB t ℓ.2.1 ++ ((capVertices c ℓ.2.2 (List.range w.length)).mapIdx
        fun i y => (D.capB t c ℓ i, y.positions)).take n, D.A b.1
      rw [take_mapIdx]
      exact D.hblocksA t c hdom ℓ n htm htree hones hlv
    rw [hzt _ n (by rw [hraw]; exact D.hvalid t c hdom ℓ htm htree)
      (by rw [hraw]; exact D.hliveWord t c hdom ℓ n htm htree hones hlv) hb, hraw]
    unfold truncPair
    rw [take_mapIdx]
  constructor
  · rintro ⟨-, -, hlv, hzt'⟩
    exact ⟨htm, hones, hlv, (hztiff hlv).mp hzt'⟩
  · rintro ⟨-, -, hlv, hov⟩
    exact ⟨⟨htm, hones⟩, htree, hlv, (hztiff hlv).mpr hov⟩

include hW hC hRd hrb hri hra snake hb hp hlsupp hT hw3 hrf in
/-- **The prefix test at the numbered atoms as a program** (Lemma 15.23: the same test at all atoms
under the requested root, a finite disjunction): one program on the cap index, the token word, the codes of the labels
and the number of an atom, deciding the prefix test at that atom on the domain. -/
theorem exists_atomPrefixProgram [Fintype Wh.Atom] (hPcap : ∀ k, P k → R.IsLetterCap k) (ha : V.BlockCoeffAlgebraic)
    {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pieceAt : (b : Fin R.letters) → Option (Fin (R.readerCount b)) → Fin V.pieces)
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces)
    (hpa : ∀ b o, pa (wemb b) o = pieceAt b o)
    {ι : Type} [Fintype ι] {M : ℕ} (eι : ι ≃ Fin M) (atomOf : ι → Wh.Atom)
    (D : ∀ i, AtomPrefixData W laws hWl P Ch code hr pa (atomOf i) z) :
    ∃ pt : Program ((ℕ × (List ExprToken × List (Fin d))) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) NB) BB,
      ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
        (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
        ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
          n ≤ (R.adjoinWire W).capCount c → (R.adjoinWire W).topLabel _ ℓ = 1 →
          (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 → ∀ i,
            (pt.run ((n, ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ)), (eι i).val) = true ↔
              ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
                ((R.adjoinWire W).cutStart (atomOf i).1 s) (n + 1)) := by
  classical
  choose test htest using fun i => exists_atomTestProgram W laws hWl P hW hC hRd hrb hri hra snake hb hp hlsupp hT
    hw3 hrf hPcap ha code hr pieceAt pa hpa (atomOf i) (D i)
  let progs : ℕ → Program (ℕ × (List ExprToken × List (Fin d))) Bool
      (prodBitEncoding NB (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))) BB :=
    fun j => if h : j < M then test (eι.symm ⟨j, h⟩) else constant _ BB false
  refine ⟨dispatchProgram progs (List.range M), ?_⟩
  intro w t c hdom ℓ n hn htop hlast i
  rw [dispatchProgram_run progs _ _ (List.range M) (List.mem_range.mpr (eι i).isLt)]
  have hp' : progs (eι i).val = test i := by
    show (if h : (eι i).val < M then test (eι.symm ⟨(eι i).val, h⟩) else constant _ BB false) = test i
    rw [dite_eq_left (eι i).isLt, Fin.eta, Equiv.symm_apply_apply]
  rw [hp']
  exact htest i t c hdom ℓ n hn htop hlast

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
