module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapBlockKeysProgram

/-!
# The finite tables of the block indices exist

Theorem 15.20 and Lemma 15.24.

A block index read from a finite table at the coupon, the labels and the keys of the outputs (the
pieces with their twists) of a tree vertex (`treeOutputKeys`), or at the coupon, the labels and the
keys of the inputs of a cap (`capInputKeys`), is read by a finite table of the coded keys
(`exists_blockTableX`, `exists_capBlockTable`). The keys range over a finite set: the coupon codes,
six label codes and, at each output of the coupon, no key or a piece with a twist code
(`keyUniverse`); and the coded key determines the block index, since the codes are injective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

/-- All words of a given length over a list of letters. -/
def allWords {α : Type} (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => A.flatMap fun a => (allWords A n).map (a :: ·)

/-- Every list of length `n` with entries in `A` is among the words of length `n` over `A`. -/
theorem mem_allWords {α : Type} (A : List α) :
    ∀ (n : ℕ) (l : List α), (∀ x ∈ l, x ∈ A) → l.length = n → l ∈ allWords A n
  | 0, [], _, _ => by simp [allWords]
  | 0, _ :: _, _, hl => by simp at hl
  | _ + 1, [], _, hl => by simp at hl
  | n + 1, a :: l, h, hl => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a (by simp), l, mem_allWords A n l (fun x hx => h x (by simp [hx])) (by simpa using hl), rfl⟩

/-- The keys of a twist code: no key, or a piece code below `p` with a twist code below `d`. -/
def optKeys (p d : ℕ) : List (Option (ℕ × ℕ)) :=
  none :: ((List.range p).flatMap fun a => (List.range d).map fun t => some (a, t))

/-- **The universe of keys**: a coupon code below `nk`, six label codes below `d` and, at each
output (or input) of the coupon in the table `len`, a key of `optKeys`. -/
def keyUniverse (len : ℕ → ℕ) (nk p d : ℕ) : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))) :=
  (List.range nk).flatMap fun k => (allWords (List.range d) 6).flatMap fun ls =>
    (allWords (optKeys p d) (len k)).map fun os => (k, (ls, os))

/-- Keys with bounded entries lie in the key universe. -/
theorem mem_keyUniverse {len : ℕ → ℕ} {nk p d : ℕ} {k : ℕ} {ls : List ℕ} {os : List (Option (ℕ × ℕ))}
    (hk : k < nk) (hls : ∀ x ∈ ls, x < d) (hl6 : ls.length = 6)
    (hos : ∀ o ∈ os, ∀ a t, o = some (a, t) → a < p ∧ t < d) (hlen : os.length = len k) :
    (k, (ls, os)) ∈ keyUniverse len nk p d := by
  simp only [keyUniverse, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨k, hk, ls, mem_allWords _ 6 ls (fun x hx => List.mem_range.mpr (hls x hx)) hl6, os,
    mem_allWords _ _ os (fun o ho => ?_) hlen, rfl⟩
  cases o with
  | none => simp [optKeys]
  | some pr =>
    obtain ⟨a, t⟩ := pr
    obtain ⟨ha, ht⟩ := hos _ ho a t rfl
    simp only [optKeys, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    exact Or.inr ⟨a, ha, t, ht, rfl⟩

/-- Reading the coded list at `i`, with the code of `1` as default, gives the code of the entry at
    `i` with default `1`. -/
theorem getD_map_code {G : Type} [One G] {d : ℕ} (code : G ↪ Fin d) (l : List G) (i : ℕ) :
    (l.map fun g => (code g).val).getD i (code 1).val = (code (l.getD i 1)).val := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The first six entries of a coded list are below `d`. -/
theorem six_lt {G : Type} [One G] {d : ℕ} (code : G ↪ Fin d) (l : List G) :
    ∀ x ∈ (List.range 6).map (fun i => (l.map fun g => (code g).val).getD
      (if (l.map fun g => (code g).val).length < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i) (code 1).val),
      x < d := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rw [getD_map_code]
  exact (code _).2

/-- Coded lists with equal first six entries have equal first six entries before coding. -/
theorem six_eq {G : Type} [One G] {d : ℕ} (code : G ↪ Fin d) (l l' : List G)
    (h : (List.range 6).map (fun i => (l'.map fun g => (code g).val).getD
        (if (l'.map fun g => (code g).val).length < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i) (code 1).val) =
      (List.range 6).map (fun i => (l.map fun g => (code g).val).getD
        (if (l.map fun g => (code g).val).length < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i) (code 1).val)) :
    vertexLabelSix l' = vertexLabelSix l := by
  funext i
  have := List.map_inj_left.mp h i.val (List.mem_range.mpr i.2)
  rw [getD_map_code, getD_map_code, List.length_map, List.length_map] at this
  exact code.injective (Fin.val_injective this)

/-- A table read at a coupon and a key function of the outputs of the coupon is determined by the
values of the key function below the number of outputs. -/
theorem table_congr {n : ℕ} {S : CouponSignature n} {K M : Type} {X : Type} {len : Fin S.coupons → ℕ}
    (blockTree : (k : Fin S.coupons) → X → (Fin (len k) → K) → M) {k k' : Fin S.coupons}
    (hk : k' = k) (s : X) (g g' : ℕ → K) (h : ∀ j, j < len k → g' j = g j) :
    blockTree k' s (fun j => g' j.val) = blockTree k s (fun j => g j.val) := by
  subst hk
  congr 1
  funext j
  exact h j.val j.2

/-- **A finite table reads the piece selected by the last reader slot** (Lemma 15.17): the piece at a
letter and its last slot when that slot is a reader of the letter, the piece at the letter with no
selecting slot otherwise. -/
theorem exists_pieceTable {n p : ℕ} (rc : Fin n → ℕ) (pieceAt : (a : Fin n) → Option (Fin (rc a)) → Fin p) :
    ∃ (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ),
      PieceTable (fun a rs => pieceAt a (rs.getLast?.bind fun i => if h : i < rc a then some ⟨i, h⟩ else none))
        keys val := by
  classical
  refine ⟨(List.finRange n).flatMap fun a => (a.val, 0) :: (List.range (rc a)).map fun i => (a.val, i + 1),
    fun key => if h : key.1 < n then
      (if hj : key.2 = 0 then pieceAt ⟨key.1, h⟩ none
        else if h2 : key.2 - 1 < rc ⟨key.1, h⟩ then pieceAt ⟨key.1, h⟩ (some ⟨key.2 - 1, h2⟩)
        else pieceAt ⟨key.1, h⟩ none).val
      else 0, ?_⟩
  intro a rs
  have h0 : (a.val, 0) ∈ (List.finRange n).flatMap fun a => (a.val, 0) :: (List.range (rc a)).map
      fun i => (a.val, i + 1) := List.mem_flatMap.mpr ⟨a, List.mem_finRange a, by simp⟩
  unfold pieceNat lastCode
  cases hl : rs.getLast? with
  | none => simp [h0, a.2, hl]
  | some i =>
    by_cases hi : i < rc a
    · have hm : (a.val, i + 1) ∈ (List.finRange n).flatMap fun a => (a.val, 0) :: (List.range (rc a)).map
          fun i => (a.val, i + 1) := List.mem_flatMap.mpr ⟨a, List.mem_finRange a, by simp [hi]⟩
      simp [hm, a.2, hi, hl]
    · have hm : (a.val, i + 1) ∉ (List.finRange n).flatMap fun a => (a.val, 0) :: (List.range (rc a)).map
          fun i => (a.val, i + 1) := by
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_map,
          List.mem_range, Prod.mk.injEq, not_exists, not_or, not_and]
        intro b
        refine ⟨fun _ h => by omega, fun j hj hb hij => ?_⟩
        have : b = a := Fin.ext hb
        subst this
        omega
      simp [hm, h0, a.2, hi, hl]

/-- **The piece table of a record datum exists**: the piece selected on a letter by its reader slots
(`RecordDatum.pieceOfTable`) is read by a finite table. -/
theorem exists_pieceTable_record {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)
    {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    ∃ (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ), PieceTable (R.pieceOfTable pieceAt) keys val :=
  exists_pieceTable R.readerCount pieceAt

variable (F : FoldTables) (T : CapFold.TwTables) {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G]
  {d : ℕ} (code : G ↪ Fin d)
  (hout : ∀ k : Fin S.coupons, F.outLetters k.val = (S.output k).map Fin.val)
  (hmul : ∀ x y : G, T.mulNat (code x).val (code y).val = (code (x * y)).val)
  (hone : T.one = (code 1).val)

include hmul hone in
/-- The block key of a tree vertex lies in the key universe. -/
theorem blockKeyX_mem (U : List (Fin p)) (v : TreeVertex S G) :
    blockKeyX F T (code 1).val (U.map Fin.val) (codeX code v) ∈
      keyUniverse (fun k => (F.outLetters k).length) S.coupons p d := by
  apply mem_keyUniverse v.coupon.2 (six_lt code v.labels) (by simp)
  · intro o ho a t hot
    simp only [List.mem_map, List.mem_range] at ho
    obtain ⟨j, _, rfl⟩ := ho
    simp only [codeX, codeV] at hot
    have hk := outKey_codeX T code hmul hone U v j
    simp only [codeX, codeV] at hk
    rw [hk] at hot
    cases hj : treeOutputKeys U v j with
    | none => simp [hj] at hot
    | some ag =>
      simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hot
      obtain ⟨rfl, rfl⟩ := hot
      exact ⟨ag.1.2, (code ag.2).2⟩
  · simp [codeX, codeV]

end TreeFold

namespace CapFold

open TreeFold (lookupX keyUniverse mem_keyUniverse six_lt six_eq table_congr)

variable (T : TwTables) {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G]
  {d : ℕ} (code : G ↪ Fin d)
  (hin : ∀ k : Fin S.coupons, T.inLetters k.val = (S.input k).map Fin.val)

/-- The key of a cap vertex lies in the key universe. -/
theorem capKey_mem (U : List (Fin p)) (x : CapVertex S G × List G) :
    capKey T (code 1).val (U.map Fin.val) (codeTw code x) ∈
      keyUniverse (fun k => (T.inLetters k).length) S.coupons p d := by
  apply mem_keyUniverse x.1.coupon.2 (six_lt code x.1.labels) (by simp)
  · intro o ho a t hot
    simp only [List.mem_map, List.mem_range] at ho
    obtain ⟨j, _, rfl⟩ := ho
    have hk := capOutKey_codeTw code U x j
    simp only [codeTw] at hk hot
    rw [hk] at hot
    cases hj : capInputKeys U x j with
    | none => simp [hj] at hot
    | some ag =>
      simp only [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hot
      obtain ⟨rfl, rfl⟩ := hot
      exact ⟨ag.1.2, (code ag.2).2⟩
  · simp [codeTw]

end CapFold

end SymPlGH.Evaluation.Odd.Record
