module

public import SymPlGH.Even.Direct.IdWordSize
public import SymPlGH.Util.SharedFacts

/-!
# The reconstruction of the identifier word on the decorated program

See Section 42. A repetition is written by the binary digits of its count, with the same doubling identity
for blocks of unequal sizes, and a power or a whole block has one address. The reconstruction of the identifier word
from the records (`idRecM`) written on the decorated program (`idRecD`): a repetition by the bits of its count, most
significant first (`repD`), a chain of identifiers (`chainD`), the subwords by two cuts (`idSliceD`, `sliceNodeD`,
`slicesNodeD`), and an isolation of unmarked orbits of width at most a bound `B` (`clampW`). On the image of a word
program over identifiers it is the reconstruction of `idRecM` with the widths bounded (`idRecD_toDeco`, `foldl_idRecD`);
below the bound it is the reconstruction itself (`foldl_idRecD_of_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

open SymPlGH.Record.Direct

/-- The state of the reconstruction on the decorated program: the program, the current word, the identifiers used. -/
abbrev IdStD := DecoProgram × ℕ × ℕ

/-- **A state of the reconstruction as a decorated state.** -/
def stToDeco (st : IdState) : IdStD := (WProg.toDeco st.1, st.2.1, st.2.2)

/-- The letter of an identifier. -/
def idLetter (c : ℕ) : DecoNode := .letter ((0, false), (c, 0))

/-- The identifier letter is the decorated unit node. -/
theorem idLetter_eq (c : ℕ) : idLetter c = (WNode.unit c).toDeco := rfl

/-! ## Repetition by the bits of the count -/

/-- The bits of a nonzero number are its parity followed by the bits of its half. -/
alias bits_of_ne := SymPlGH.Shared.bits_of_ne

/-- One bit of a repetition by doubling: the word doubled, and the repeated word appended after a one. -/
def repStepD (a : ℕ) (q : DecoProgram × ℕ) (b : Bool) : DecoProgram × ℕ :=
  if b then DecoProgram.push (DecoProgram.push q.1 (.cat q.2 q.2)).1 (.cat (DecoProgram.push q.1 (.cat q.2 q.2)).2 a)
  else DecoProgram.push q.1 (.cat q.2 q.2)

/-- **A repetition by doubling on the decorated program**, by the bits of the count, most significant first. -/
def repD (ps : DecoProgram) (a n : ℕ) : DecoProgram × ℕ :=
  n.bits.reverse.foldl (repStepD a) (DecoProgram.push ps .empty)

/-- **The repetition on the decorated program is the repetition by doubling.** -/
theorem repD_toDeco (ps : WProg) (a : ℕ) : ∀ n,
    repD (WProg.toDeco ps) a n = (WProg.toDeco (WProg.rep ps a n).1, (WProg.rep ps a n).2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [WProg.rep]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceDIte]
    exact WProg.push_toDeco ps .nil
  · simp only [hn, ↓reduceDIte]
    have hrec := ih (n / 2) (by omega)
    unfold repD at hrec ⊢
    rw [bits_of_ne hn, List.reverse_cons, List.foldl_append, hrec, List.foldl_cons, List.foldl_nil]
    generalize WProg.rep ps a (n / 2) = q
    unfold repStepD
    have h1 : DecoProgram.push (WProg.toDeco q.1) (.cat q.2 q.2) =
        (WProg.toDeco (WProg.push q.1 (.cat q.2 q.2)).1, (WProg.push q.1 (.cat q.2 q.2)).2) :=
      WProg.push_toDeco q.1 (.cat q.2 q.2)
    by_cases hb : n % 2 = 0
    · simp only [↓reduceIte, hb]
      exact h1
    · simp only [show decide (n % 2 = 1) = true by simp; omega, ↓reduceIte, hb]
      rw [h1]
      exact WProg.push_toDeco _ (.cat _ a)

/-! ## Chains of identifiers -/

/-- One identifier of a chain: its letter, and the chain extended by it. -/
def chainStepD (q : DecoProgram × ℕ) (x : ℕ) : DecoProgram × ℕ :=
  DecoProgram.push (DecoProgram.push q.1 (idLetter x)).1 (.cat q.2 (DecoProgram.push q.1 (idLetter x)).2)

/-- **A chain of identifiers on the decorated program.** -/
def chainD (ps : DecoProgram) (l : List ℕ) : DecoProgram × ℕ := l.foldl chainStepD (DecoProgram.push ps .empty)

/-- Folding the decorated chain step agrees with decoding the folded chain step. -/
theorem foldl_chainStepD : ∀ (l : List ℕ) (q : WProg × ℕ),
    l.foldl chainStepD (WProg.toDeco q.1, q.2) =
      (WProg.toDeco (l.foldl WProg.chainStep q).1, (l.foldl WProg.chainStep q).2)
  | [], _ => rfl
  | x :: l, q => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_chainStepD l (WProg.chainStep q x)]
      congr 1
      unfold chainStepD WProg.chainStep
      rw [idLetter_eq, WProg.push_toDeco]
      exact WProg.push_toDeco _ (.cat q.2 _)

/-- **The chain on the decorated program is the chain of values.** -/
theorem chainD_toDeco (ps : WProg) (l : List ℕ) :
    chainD (WProg.toDeco ps) l = (WProg.toDeco (WProg.chainOf ps l).1, (WProg.chainOf ps l).2) := by
  unfold chainD WProg.chainOf
  rw [show DecoNode.empty = WNode.nil.toDeco from rfl, WProg.push_toDeco]
  exact foldl_chainStepD l _

/-! ## Subwords -/

/-- **A subword on the decorated program**, by two cuts. -/
def idSliceD (ps : DecoProgram) (i s l : ℕ) : DecoProgram × ℕ :=
  DecoProgram.piece (DecoProgram.piece ps i s false).1 (DecoProgram.piece ps i s false).2 l true

/-- **The word of a slice on the decorated program**, reversed by a dual. -/
def sliceNodeD (ps : DecoProgram) (root : ℕ) (sl : ℕ × ℕ × Bool) : DecoProgram × ℕ :=
  if sl.2.2 then DecoProgram.push (idSliceD ps root sl.1 sl.2.1).1 (.dual (idSliceD ps root sl.1 sl.2.1).2)
  else idSliceD ps root sl.1 sl.2.1

/-- The decorated slice node agrees with decoding the slice node. -/
theorem sliceNodeD_toDeco (ps : WProg) (root : ℕ) (sl : ℕ × ℕ × Bool) :
    sliceNodeD (WProg.toDeco ps) root sl =
      (WProg.toDeco (WProg.sliceNode ps root sl).1, (WProg.sliceNode ps root sl).2) := by
  unfold sliceNodeD WProg.sliceNode idSliceD
  rw [WProg.slice_toDeco]
  by_cases h : sl.2.2
  · simp only [h, ↓reduceIte]
    exact WProg.push_toDeco _ (.rev _)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- One slice of a concatenation: its word, appended to the current word. -/
def slicesStepD (root : ℕ) (st : DecoProgram × ℕ) (sl : ℕ × ℕ × Bool) : DecoProgram × ℕ :=
  DecoProgram.push (sliceNodeD st.1 root sl).1 (.cat st.2 (sliceNodeD st.1 root sl).2)

/-- **The concatenation of slices on the decorated program.** -/
def slicesNodeD (ps : DecoProgram) (root acc : ℕ) (sls : List (ℕ × ℕ × Bool)) : DecoProgram × ℕ :=
  sls.foldl (slicesStepD root) (ps, acc)

/-- The decorated slices node agrees with decoding the slices node. -/
theorem slicesNodeD_toDeco (root : ℕ) : ∀ (sls : List (ℕ × ℕ × Bool)) (ps : WProg) (acc : ℕ),
    slicesNodeD (WProg.toDeco ps) root acc sls =
      (WProg.toDeco (WProg.slicesNode ps root acc sls).1, (WProg.slicesNode ps root acc sls).2)
  | [], _, _ => rfl
  | sl :: rest, ps, acc => by
      unfold slicesNodeD
      rw [List.foldl_cons, WProg.slicesNode]
      have h : slicesStepD root (WProg.toDeco ps, acc) sl =
          (WProg.toDeco (WProg.push (WProg.sliceNode ps root sl).1 (.cat acc (WProg.sliceNode ps root sl).2)).1,
            (WProg.push (WProg.sliceNode ps root sl).1 (.cat acc (WProg.sliceNode ps root sl).2)).2) := by
        unfold slicesStepD
        rw [sliceNodeD_toDeco]
        exact WProg.push_toDeco _ (.cat acc _)
      rw [h]
      exact slicesNodeD_toDeco root rest _ _

/-! ## One record -/

/-- **A record with the width of an isolation of unmarked orbits bounded by `B`.** -/
def clampW (B : ℕ) : MRecord → MRecord
  | .iso w ρ false => .iso (min w B) ρ false
  | x => x

/-- **One record of the reconstruction on the decorated program**, the width of an isolation of unmarked orbits
bounded by `B`. -/
def idRecD (B : ℕ) (st : IdStD) : MRecord → IdStD
  | .iso w _ true =>
      let u := DecoProgram.push st.1 (idLetter 0)
      let q := repD u.1 u.2 w
      let r := DecoProgram.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2)
  | .iso w ρ false =>
      let q := chainD st.1 (isoIds st.2.2 (min w B) ρ)
      let r := DecoProgram.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2 + isoCount (min w B) ρ)
  | .move l s ρ =>
      let q := sliceNodeD st.1 st.2.1 (s, l, ρ)
      let r := DecoProgram.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2)
  | .batch k sl =>
      let e := DecoProgram.push st.1 .empty
      let b := slicesNodeD e.1 st.2.1 e.2 sl
      let q := repD b.1 b.2 k
      let r := DecoProgram.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2)

/-- **On the image of a word program over identifiers, a record on the decorated program is the record with the
width bounded.** -/
theorem idRecD_toDeco (B : ℕ) (st : IdState) (x : MRecord) :
    idRecD B (stToDeco st) x = stToDeco (idRecM st (clampW B x)) := by
  obtain ⟨wp, root, c⟩ := st
  cases x with
  | iso w ρ m =>
      cases m with
      | true =>
          simp only [idRecD, clampW, idRecM, idRec, stToDeco, ↓reduceIte]
          rw [idLetter_eq, WProg.push_toDeco, repD_toDeco, show DecoNode.cat root
            (WProg.rep (WProg.push wp (.unit 0)).1 (WProg.push wp (.unit 0)).2 w).2 =
              (WNode.cat root (WProg.rep (WProg.push wp (.unit 0)).1 (WProg.push wp (.unit 0)).2 w).2).toDeco from rfl,
            WProg.push_toDeco]
      | false =>
          simp only [idRecD, clampW, idRecM, idRec, stToDeco, Bool.false_eq_true, ↓reduceIte]
          rw [chainD_toDeco, show DecoNode.cat root (WProg.chainOf wp (isoIds c (min w B) ρ)).2 =
              (WNode.cat root (WProg.chainOf wp (isoIds c (min w B) ρ)).2).toDeco from rfl, WProg.push_toDeco]
          rfl
  | move l s ρ =>
      simp only [idRecD, clampW, idRecM, idRec, stToDeco]
      rw [sliceNodeD_toDeco, show DecoNode.cat root (WProg.sliceNode wp root (s, l, ρ)).2 =
          (WNode.cat root (WProg.sliceNode wp root (s, l, ρ)).2).toDeco from rfl, WProg.push_toDeco]
      rfl
  | batch k sl =>
      simp only [idRecD, clampW, idRecM, stToDeco]
      rw [show DecoNode.empty = WNode.nil.toDeco from rfl, WProg.push_toDeco, slicesNodeD_toDeco, repD_toDeco,
        show ∀ a b : ℕ, DecoNode.cat a b = (WNode.cat a b).toDeco from fun _ _ => rfl, WProg.push_toDeco]

/-- **The reconstruction on the decorated program is the reconstruction with the widths bounded.** -/
theorem foldl_idRecD (B : ℕ) : ∀ (rs : List MRecord) (st : IdState),
    rs.foldl (idRecD B) (stToDeco st) = stToDeco ((rs.map (clampW B)).foldl idRecM st)
  | [], _ => rfl
  | x :: rs, st => by
      rw [List.foldl_cons, idRecD_toDeco, foldl_idRecD B rs, List.map_cons, List.foldl_cons]

/-- Below the bound the widths are kept. -/
theorem map_clampW {B : ℕ} : ∀ {rs : List MRecord}, (∀ w ρ, MRecord.iso w ρ false ∈ rs → w ≤ B) →
    rs.map (clampW B) = rs
  | [], _ => rfl
  | x :: rs, h => by
      rw [List.map_cons, map_clampW (fun w ρ hw => h w ρ (List.mem_cons_of_mem x hw))]
      congr 1
      cases x with
      | iso w ρ m =>
          cases m
          · simp only [clampW, Nat.min_eq_left (h w ρ List.mem_cons_self)]
          · rfl
      | move _ _ _ => rfl
      | batch _ _ => rfl

/-- **Below the bound, the reconstruction on the decorated program is the reconstruction.** -/
theorem foldl_idRecD_of_le {B : ℕ} {rs : List MRecord} (h : ∀ w ρ, MRecord.iso w ρ false ∈ rs → w ≤ B)
    (st : IdState) : rs.foldl (idRecD B) (stToDeco st) = stToDeco (rs.foldl idRecM st) := by
  rw [foldl_idRecD, map_clampW h]

end SymPlGH.Algorithm.Bands
