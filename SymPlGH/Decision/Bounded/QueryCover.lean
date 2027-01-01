module

public import SymPlGH.Decision.Bounded.SkelBound
public import SymPlGH.Decision.Bounded.BalShapeUniv
public import SymPlGH.Decision.Compile.Bal.RNest
public import SymPlGH.Decision.Compile.Bal.Spanning

/-!
# A query list covering the spaces `H`

Theorem 45.2.
The pairs of words whose symmetric maps enter the spaces `H` of the listed checks of data matching a shape
have at most `4 (B + 3)²` leaves when every number and list length of the shape is at most `B`
(`Model.nlv_hpairs_le`): their words are decoded from token lists of the shape, words of the decompositions
and right-nested words of the listed generators, read along those decompositions. The query list `allQ N D`
of all pairs of words of depth at most `D` in `N` letters therefore covers them (`Model.covers_allQ`), and its
numbers are bounded in terms of `N` and `D` alone (`tyMax_allQ_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile

/-! ### Leaves -/

/-- The number of leaves of a word, empty leaves included. -/
def nlv {α : Type} (W : Word α) : ℕ := (leaves W).length

/-- The empty word has one leaf. -/
@[simp] theorem nlv_empty {α : Type} : nlv (Word.empty : Word α) = 1 := rfl
/-- A single letter has one leaf. -/
@[simp] theorem nlv_letter {α : Type} (a : α) : nlv (Word.letter a) = 1 := rfl
/-- The leaf count of a tensor of words is the sum of the leaf counts. -/
@[simp] theorem nlv_tensor {α : Type} (U V : Word α) : nlv (Word.tensor U V) = nlv U + nlv V := by
  simp [nlv, leaves]

/-- Decoding the letters keeps the leaf count. -/
theorem nlv_wdec {α : Type} (f : ℕ → Option α) : ∀ W : Word ℕ, nlv (wdec f W) = nlv W
  | .empty => rfl
  | .letter c => by simp only [wdec]; cases f c <;> rfl
  | .tensor U V => by simp only [wdec, nlv_tensor, nlv_wdec f U, nlv_wdec f V]

/-- Folding the word-building step over any list from `none` gives `none`. -/
alias foldl_wstep_none := SymPlGH.Decision.Compile.Bal.Prog.foldl_wstep_none

/-- Each word-building step adds at most one leaf to the total leaf count. -/
theorem sum_nlv_foldl : ∀ (l : List ℕ) (st st' : List (Word ℕ)), l.foldl wstep (some st) = some st' →
    (st'.map nlv).sum ≤ (st.map nlv).sum + l.length
  | [], st, st', h => by simp only [List.foldl_nil, Option.some.injEq] at h; subst h; simp
  | c :: l, st, st', h => by
    have h' : l.foldl wstep (wstep (some st) c) = some st' := h
    rcases c with _ | _ | c
    · have := sum_nlv_foldl l _ st' h'
      simp only [List.map_cons, List.sum_cons, nlv_empty, List.length_cons] at this ⊢
      omega
    · rcases st with _ | ⟨v, _ | ⟨u, st⟩⟩
      · rw [show wstep (some []) 1 = none from rfl, foldl_wstep_none] at h'; cases h'
      · rw [show wstep (some [v]) 1 = none from rfl, foldl_wstep_none] at h'; cases h'
      · have := sum_nlv_foldl l _ st' h'
        simp only [List.map_cons, List.sum_cons, nlv_tensor, List.length_cons] at this ⊢
        omega
    · have := sum_nlv_foldl l _ st' h'
      simp only [List.map_cons, List.sum_cons, nlv_letter, List.length_cons] at this ⊢
      omega

/-- The decoded word of a token list has at most one more leaf than tokens. -/
theorem nlv_decW_le (l : List ℕ) : nlv (decW l) ≤ l.length + 1 := by
  unfold decW
  split
  · rename_i w h
    have := sum_nlv_foldl l [] [w] h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    omega
  · simp

/-- A leaf word has one leaf. -/
theorem nlv_leafO {α : Type} (x : Option α) : nlv (leafO x) = 1 := by cases x <;> rfl

/-- The right-nested word of a list of optional letters has at most one more leaf than the list has
    entries. -/
theorem nlv_rnest_le {α : Type} : ∀ l : List (Option α), nlv (rnest l) ≤ l.length + 1
  | [] => by simp [rnest]
  | [x] => by simp [rnest, nlv_leafO]
  | x :: y :: l => by
    have := nlv_rnest_le (y :: l)
    simp only [rnest, nlv_tensor, nlv_leafO, List.length_cons] at this ⊢
    omega

/-- The canonical word of a shape on a list of letters has at most one more leaf than the list has
    entries. -/
theorem nlv_canonS_le (s : Shape) (l : List ℕ) : nlv (s.canonS l) ≤ l.length + 1 := by
  unfold Shape.canonS; rw [nlv_wdec]; exact nlv_decW_le l

/-- The canonical general word of a code list has at most one more leaf than codes. -/
theorem nlv_canonG_le (s : Shape) (l : List ℕ) : nlv (s.canonG l) ≤ l.length + 1 := by
  unfold Shape.canonG; exact (nlv_rnest_le _).trans (by simp)

section Enc

universe u v

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.Preadditive C] {κ Λ : Type} {R : κ → C} {D : Λ → C}

/-- **The words of the encodings** have at most `|U| + L_e |Y|` leaves. -/
theorem nlv_enc_le (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) {Le : ℕ} (hLe : 1 ≤ Le)
    (hE : ∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 ≤ Le) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), ∀ q ∈ enc P E Y i U, nlv q.2.1 ≤ nlv U + Le * nlv Y
  | .empty, i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; simp
  | .letter (.inl a), i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq; simp only [nlv_tensor, nlv_letter]; omega
  | .letter (.inr l), i, U, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have := hE i l x hx
    simp only [nlv_tensor, nlv_letter]; omega
  | .tensor Y₁ Y₂, i, U, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    have h1 := nlv_enc_le P E hLe hE Y₁ i U p hp
    have h2 := nlv_enc_le P E hLe hE Y₂ p.1 p.2.1 q' hq'
    simp only [nlv_tensor, Nat.mul_add] at h1 h2 ⊢
    omega

end Enc

/-! ### Token lengths from the size of a shape -/

/-- The largest number in a member of a list is at most the largest number in the list. -/
theorem tyMax_mem_le {a : Ty} {l : List a.denote} {x : a.denote} (hx : x ∈ l) :
    tyMax a x ≤ tyMax (.list a) l :=
  (le_foldr_max (List.mem_map_of_mem hx)).trans (le_max_right _ _)

/-- The length of a list of naturals is at most its largest number or length. -/
theorem length_le_tyMax_nat (l : List ℕ) : l.length ≤ tyMax (.list .nat) l := le_max_left _ _

section Shape

variable {s : Shape} {B : ℕ} (hB : tyMax Prog.shapeT (Shape.strip s) ≤ B)
include hB

/-- Every listed map `b` of a shape within the bound `B` has a word of at most `B` tokens. -/
theorem bmaps_tok_le {b : ℕ × ℕ × List ℕ × ℕ} (hb : b ∈ s.bmaps) : b.2.2.1.length ≤ B := by
  have h1 := tyMax_mem_le (a := Prog.bmT) hb
  have h2 : tyMax (.list Prog.bmT) s.bmaps ≤ tyMax Prog.shapeT (Shape.strip s) := by
    show _ ≤ max _ (max _ (max _ (max _ (max _ (max _ _)))))
    simp only [Shape.bmaps, Shape.strip]; omega
  have h3 : b.2.2.1.length ≤ tyMax Prog.bmT b := by
    show _ ≤ max _ (max _ (max _ _)); have := length_le_tyMax_nat b.2.2.1; omega
  omega

/-- Every listed entry of a shape within the bound `B` has a word of at most `B` tokens. -/
theorem eall_tok_le {x : ℕ × List ℕ × ℕ} (hx : x ∈ s.eall) : x.2.1.length ≤ B := by
  unfold Shape.eall at hx
  obtain ⟨R, hR, hxR⟩ := List.mem_flatten.1 hx
  obtain ⟨E, hE, hRE⟩ := List.mem_flatten.1 hR
  have h1 := tyMax_mem_le (a := Prog.eblT) hxR
  have h2 := tyMax_mem_le (a := .list Prog.eblT) hRE
  have h3 := tyMax_mem_le (a := .list (.list Prog.eblT)) hE
  have h4 : tyMax (.list (.list (.list Prog.eblT))) s.eblocks ≤ tyMax Prog.shapeT (Shape.strip s) := by
    show _ ≤ max _ (max _ (max _ (max _ (max _ (max _ (max _ _))))))
    simp only [Shape.eblocks, Shape.strip]; omega
  have h5 : x.2.1.length ≤ tyMax Prog.eblT x := by
    show _ ≤ max _ (max _ _); have := length_le_tyMax_nat x.2.1; omega
  omega

/-- Both words of every symmetric generator of a shape within `B` have at most `B` tokens. -/
theorem symGens_tok_le {g : List ℕ × List ℕ × ℕ} (hg : g ∈ s.symGens) :
    g.1.length ≤ B ∧ g.2.1.length ≤ B := by
  have h1 := tyMax_mem_le (a := Prog.genT) hg
  have h2 : tyMax (.list Prog.genT) s.symGens ≤ tyMax Prog.shapeT (Shape.strip s) := by
    show _ ≤ max _ (max _ (max _ (max _ (max _ (max _ (max _ (max _ _)))))))
    simp only [Shape.symGens, Shape.strip]; omega
  have h3 : g.1.length ≤ tyMax Prog.genT g ∧ g.2.1.length ≤ tyMax Prog.genT g := by
    show _ ≤ max _ (max _ _) ∧ _ ≤ max _ (max _ _)
    have := length_le_tyMax_nat g.1; have := length_le_tyMax_nat g.2.1; omega
  omega

/-- Both words of every category generator of a shape within `B` have at most `B` tokens. -/
theorem catGens_tok_le {g : List ℕ × List ℕ × ℕ} (hg : g ∈ s.catGens) :
    g.1.length ≤ B ∧ g.2.1.length ≤ B := by
  have h1 := tyMax_mem_le (a := Prog.genT) hg
  have h2 : tyMax (.list Prog.genT) s.catGens ≤ tyMax Prog.shapeT (Shape.strip s) := by
    show _ ≤ max _ (max _ (max _ (max _ (max _ (max _ (max _ (max _ (max _ _))))))))
    simp only [Shape.catGens, Shape.strip]; omega
  have h3 : g.1.length ≤ tyMax Prog.genT g ∧ g.2.1.length ≤ tyMax Prog.genT g := by
    show _ ≤ max _ (max _ _) ∧ _ ≤ max _ (max _ _)
    have := length_le_tyMax_nat g.1; have := length_le_tyMax_nat g.2.1; omega
  omega

/-- Both words of every symmetric generator, including the standard ones, have at most `B + 3`
    tokens. -/
theorem allSym_tok_le {g : List ℕ × List ℕ × ℕ} (hg : g ∈ s.allSym) :
    g.1.length ≤ B + 3 ∧ g.2.1.length ≤ B + 3 := by
  rcases List.mem_append.1 hg with hg | hg
  · have := symGens_tok_le hB hg; omega
  · simp only [Shape.swapGens, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨a, -, b, -, rfl⟩ := hg
    simp [encW]

end Shape

/-! ### The pairs entering `H` -/

/-- The bound `4 (B + 3)²` on the leaves of the pairs entering `H`. -/
def hLeaves (B : ℕ) : ℕ := 4 * (B + 3) ^ 2

/-- In matching data of a shape within `B`, the words of all pairs of the spaces `H` have bounded
    leaf counts. -/
theorem Model.nlv_hpairs_le {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} (hD : Dt.Matches)
    {B : ℕ} (hB : tyMax Prog.shapeT (Shape.strip s) ≤ B) :
    ∀ p ∈ M.hpairs Dt, nlv p.1 ≤ hLeaves B ∧ nlv p.2 ≤ hLeaves B := by
  have hbm : ∀ b ∈ s.bmaps, nlv (s.canonS b.2.2.1) ≤ B + 4 := fun b hb =>
    (nlv_canonS_le s _).trans (by have := bmaps_tok_le hB hb; omega)
  have hea : ∀ x ∈ s.eall, nlv (s.canonS x.2.1) ≤ B + 4 := fun x hx =>
    (nlv_canonS_le s _).trans (by have := eall_tok_le hB hx; omega)
  have hsy : ∀ g ∈ s.allSym, nlv (s.canonS g.1) ≤ B + 4 ∧ nlv (s.canonS g.2.1) ≤ B + 4 := fun g hg => by
    have := allSym_tok_le hB hg
    exact ⟨(nlv_canonS_le s _).trans (by omega), (nlv_canonS_le s _).trans (by omega)⟩
  have hblk : ∀ i l, ∀ x ∈ Dt.E.blocks i l, nlv x.2.1 ≤ B + 4 := fun i l x hx => by
    obtain ⟨e, he, hr⟩ := Model.word_of_block hD hx
    rw [hr]; exact hea e he
  have henc : ∀ g ∈ s.catGens, ∀ i, ∀ q ∈ enc Dt.P Dt.E (s.canonG g.1) i .empty,
      nlv q.2.1 ≤ 1 + (B + 4) * (B + 4) := fun g hg i q hq => by
    have h1 := nlv_enc_le Dt.P Dt.E (by omega) hblk _ i .empty q hq
    have h2 := (nlv_canonG_le s g.1).trans (by have := (catGens_tok_le hB hg).1; omega :
      g.1.length + 1 ≤ B + 4)
    simp only [nlv_empty] at h1
    exact h1.trans (by have := Nat.mul_le_mul_left (B + 4) h2; omega)
  have henc' : ∀ g ∈ s.catGens, ∀ i, ∀ q ∈ enc Dt.P Dt.E (s.canonG g.2.1) i .empty,
      nlv q.2.1 ≤ 1 + (B + 4) * (B + 4) := fun g hg i q hq => by
    have h1 := nlv_enc_le Dt.P Dt.E (by omega) hblk _ i .empty q hq
    have h2 := (nlv_canonG_le s g.2.1).trans (by have := (catGens_tok_le hB hg).2; omega :
      g.2.1.length + 1 ≤ B + 4)
    simp only [nlv_empty] at h1
    exact h1.trans (by have := Nat.mul_le_mul_left (B + 4) h2; omega)
  -- the needed pairs
  have hneed : ∀ p ∈ M.needed Dt, nlv p.1 ≤ 1 + (B + 4) * (B + 4) + 2 * (B + 4) ∧
      nlv p.2 ≤ 1 + (B + 4) * (B + 4) + 2 * (B + 4) := by
    intro p hp
    simp only [Model.needed, List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with (((((⟨b, hb, b', hb', rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, x, hx, y, hy, rfl⟩) |
      ⟨x, hx, y, hy, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, i, -, q, hq, q', hq', rfl⟩)
    · have := hbm b hb; have := hbm b' hb'; simp only [nlv_tensor, nlv_empty]; constructor <;> nlinarith
    · have := hbm b hb; simp only [nlv_empty]; constructor <;> nlinarith
    · have := hea x hx; have := hbm b hb; have := hea y hy
      simp only [nlv_tensor, nlv_empty]; constructor <;> nlinarith
    · have := hea x hx; have := hea y hy; constructor <;> nlinarith
    · have := hsy g hg; constructor <;> nlinarith
    · have := henc g hg i q hq; have := henc' g hg i q' hq'; constructor <;> dsimp only <;> omega
  intro p hp
  simp only [Model.hpairs, List.mem_flatMap, List.mem_cons, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl | ⟨b, hb, rfl⟩⟩ := hp
  · have := hneed p₀ hp₀
    simp only [nlv_tensor, nlv_empty, hLeaves]
    constructor <;> nlinarith
  · have := hneed p₀ hp₀; have := hbm b hb
    simp only [nlv_tensor, hLeaves]
    constructor <;> nlinarith

/-! ### All pairs of words of bounded depth -/

/-- The depth of a word. -/
def wdepth {α : Type} : Word α → ℕ
  | .empty => 0
  | .letter _ => 0
  | .tensor U V => max (wdepth U) (wdepth V) + 1

/-- The depth of a word is less than its number of leaves. -/
theorem wdepth_lt_nlv {α : Type} : ∀ W : Word α, wdepth W < nlv W
  | .empty => by simp [wdepth]
  | .letter _ => by simp [wdepth]
  | .tensor U V => by
    have := wdepth_lt_nlv U; have := wdepth_lt_nlv V
    simp only [wdepth, nlv_tensor]; omega

/-- The words in the letters `0, …, N - 1` of depth at most `D`. -/
def wordsD (N : ℕ) : ℕ → List (Word ℕ)
  | 0 => .empty :: (List.range N).map .letter
  | D + 1 => (.empty :: (List.range N).map .letter) ++
      (wordsD N D).flatMap fun U => (wordsD N D).map fun V => .tensor U V

/-- Every word over `Fin N` of depth at most `D` occurs, in coded form, in the enumeration `wordsD
    N D`. -/
theorem wN_mem_wordsD {N : ℕ} : ∀ (D : ℕ) (U : Word (Fin N)), wdepth U ≤ D → wN U ∈ wordsD N D
  | 0, .empty, _ => by simp [wordsD, wN]
  | D + 1, .empty, _ => by simp [wordsD, wN]
  | 0, .letter a, _ => by simp [wordsD, wN, a.isLt]
  | D + 1, .letter a, _ => by simp [wordsD, wN, a.isLt]
  | 0, .tensor U V, h => absurd h (by simp [wdepth])
  | D + 1, .tensor U V, h => by
    simp only [wdepth] at h
    simp only [wordsD, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨wN U, wN_mem_wordsD D U (by omega), wN V, wN_mem_wordsD D V (by omega), rfl⟩

/-- The number of words of depth at most `D` in `N` letters. -/
def cntW (N : ℕ) : ℕ → ℕ
  | 0 => N + 1
  | D + 1 => N + 1 + cntW N D * cntW N D

/-- The enumeration `wordsD N D` has `cntW N D` entries. -/
theorem length_wordsD (N : ℕ) : ∀ D, (wordsD N D).length = cntW N D
  | 0 => by simp [wordsD, cntW]
  | D + 1 => by
    simp only [wordsD, cntW, List.length_append, List.length_cons, List.length_map, List.length_range,
      List.length_flatMap, length_wordsD N D]
    simp [List.sum_replicate, length_wordsD N D]

/-- Every word of `wordsD N D` has a code of fewer than `2^(D+1)` tokens, each at most `N + 1`. -/
theorem encW_wordsD {N : ℕ} (D : ℕ) : ∀ W : Word ℕ, W ∈ wordsD N D →
    (encW W).length + 1 ≤ 2 ^ (D + 1) ∧ ∀ t ∈ encW W, t ≤ N + 1 := by
  have base : ∀ D' (W : Word ℕ), W ∈ Word.empty :: (List.range N).map Word.letter →
      (encW W).length + 1 ≤ 2 ^ (D' + 1) ∧ ∀ t ∈ encW W, t ≤ N + 1 := by
    intro D' W hW
    have h2 : 2 ≤ 2 ^ (D' + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (D' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases List.mem_cons.1 hW with rfl | hW
    · simp only [encW, List.length_singleton, List.mem_singleton]
      exact ⟨h2, fun t ht => by omega⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hW
      simp only [encW, List.length_singleton, List.mem_singleton]
      exact ⟨h2, fun t ht => by rw [List.mem_range] at hc; omega⟩
  induction D with
  | zero => exact fun W h => base 0 W h
  | succ D ih =>
    intro W h
    simp only [wordsD, List.mem_append] at h
    rcases h with h | h
    · exact base _ W h
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨U, hU, V, hV, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih U hU
      obtain ⟨h3, h4⟩ := ih V hV
      simp only [encW, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [pow_succ (2 : ℕ) (D + 1)]; omega
      · rcases ht with (ht | ht) | ht
        · exact h2 t ht
        · exact h4 t ht
        · omega

/-- **All pairs of words of depth at most `D` in `N` letters**, with empty diagram lists. -/
def allQ (N D : ℕ) : List (List ℕ × List ℕ × List (List ℕ)) :=
  (wordsD N D).flatMap fun U => (wordsD N D).map fun V => (encW U, encW V, [])

/-- **All pairs of words of depth at most `hLeaves B` cover the spaces `H`.** -/
theorem Model.covers_allQ {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} (hD : Dt.Matches)
    {B D : ℕ} (hB : tyMax Prog.shapeT (Shape.strip s) ≤ B) (hBD : hLeaves B ≤ D) :
    M.Covers Dt (allQ s.nsym D) := by
  intro p hp
  obtain ⟨h1, h2⟩ := Model.nlv_hpairs_le hD hB p hp
  have d1 := wdepth_lt_nlv p.1
  have d2 := wdepth_lt_nlv p.2
  refine ⟨(encW (wN p.1), encW (wN p.2), []), ?_, s.canonS_encW p.1, s.canonS_encW p.2⟩
  exact List.mem_flatMap.2 ⟨wN p.1, wN_mem_wordsD D p.1 (by omega),
    List.mem_map.2 ⟨wN p.2, wN_mem_wordsD D p.2 (by omega), rfl⟩⟩

/-- The bound on the numbers of `allQ N D`. -/
def qBound (N D : ℕ) : ℕ := cntW N D * cntW N D + 2 ^ (D + 1) + N + 1

/-- The largest number in the list of all queries `allQ N D` is at most `qBound N D`. -/
theorem tyMax_allQ_le (N D : ℕ) : tyMax (.list Prog.queryT) (allQ N D) ≤ qBound N D := by
  refine tyMax_list_le ?_ fun q hq => ?_
  · simp only [allQ, List.length_flatMap, List.length_map, length_wordsD]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_wordsD, qBound]
    have := Nat.zero_le (2 ^ D)
    have := Nat.zero_le (2 ^ (D + 1))
    omega
  · simp only [allQ, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨U, hU, V, hV, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := encW_wordsD D U hU
    obtain ⟨h3, h4⟩ := encW_wordsD D V hV
    have tU : tyMax (.list .nat) (encW U) ≤ qBound N D :=
      tyMax_list_le (by unfold qBound; omega) fun t ht => (h2 t ht).trans (by unfold qBound; omega)
    have tV : tyMax (.list .nat) (encW V) ≤ qBound N D :=
      tyMax_list_le (by unfold qBound; omega) fun t ht => (h4 t ht).trans (by unfold qBound; omega)
    exact max_le tU (max_le tV (tyMax_list_le (by simp) (by simp)))

end SymPlGH.Decision.Bounded
