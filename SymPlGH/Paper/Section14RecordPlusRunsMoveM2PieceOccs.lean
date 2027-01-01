module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotChain
public import SymPlGH.Paper.Section14RecordMoveM2Word

/-!
# The occurrences in the string of the pieces (Lemma 14.8, Lemma 14.40, the occurrences at the crossing `K₀`)

The node `Y` of the string of the pieces (`writePieces`) is the first piece followed, one concatenation at a time, by
the others. In the expansion of a program extending it (`Cat.FlatCat`), the occurrences of a node in `Y` are the
occurrences in the pieces, each moved by the letters of the pieces before it, and the concatenations written, each
at the start (`PieceChar`, `writePieces_pieceChar`). So an occurrence in a piece is one in `Y`
(`pieces_occ_Y`); an occurrence of an old node in `Y` is one in a piece (`Y_occ_pieces`); and a node written for the
string occurs in `Y` at most once (`Y_occ_new_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- The ports of the piece nodes, read forwards. -/
def piecePorts (ws : WordProgram) (Dn : List ℕ) : List (ℕ × Bool) := Dn.map fun p => (Cat.flatAddr ws p, false)

/-- **The occurrences of `q` in the node `a` are those in the pieces `Dn`, moved, and those of the concatenations
`C`, at the start.** -/
def PieceChar (ws : WordProgram) (q a : ℕ) (Dn C : List ℕ) : Prop :=
  ∀ kd, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) ↔
    (q ∈ C ∧ kd = (0, false)) ∨ ∃ L₀ w R₀ kd', piecePorts Cat ws Dn = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w ∧ kd = (Cat.pLen ws L₀ + kd'.1, kd'.2)

variable {Cat}

theorem getD_lt_of_backward {ws : WordProgram} (hB : Backward ws) {c a p : ℕ} (hc : c < ws.length)
    (h : ws.getD c .empty = .cat a p) : a < c ∧ p < c := by
  have := hB c hc
  rw [List.getD_eq_getElem _ _ hc] at h
  rw [h] at this; exact this

theorem pieceChar_single (ws : WordProgram) (q a : ℕ) : PieceChar Cat ws q a [a] [] := by
  intro kd
  constructor
  · intro h
    exact .inr ⟨[], _, [], kd, rfl, h, by simp [PlusCatalogue.pLen]⟩
  · rintro (⟨h, -⟩ | ⟨L₀, w, R₀, kd', hW, hk, rfl⟩)
    · simp at h
    · have hL : L₀ = [] := by
        cases L₀ with
        | nil => rfl
        | cons _ t => simp [piecePorts] at hW
      subst hL
      simp only [piecePorts, List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at hW
      obtain ⟨rfl, -⟩ := hW
      simpa [PlusCatalogue.pLen] using hk

theorem snoc_split {α : Type} {l L₀ R₀ : List α} {a w : α} (h : l ++ [a] = L₀ ++ w :: R₀) :
    (∃ R, l = L₀ ++ w :: R ∧ R₀ = R ++ [a]) ∨ (L₀ = l ∧ w = a ∧ R₀ = []) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, List.singleton_eq] at h2
      simp only [List.append_nil] at h1
      exact .inr ⟨h1, h2.1.symm, h2.2.symm⟩
    | cons b t => simp at h2
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      simp only [List.append_nil] at h1
      exact .inr ⟨h1.symm, h2.1, h2.2⟩
    | cons b t =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨t, h1, rfl⟩

theorem pLen_piecePorts_snoc {ws : WordProgram} (Dn : List ℕ) (p : ℕ) :
    Cat.pLen ws (piecePorts Cat ws (Dn ++ [p])) = Cat.pLen ws (piecePorts Cat ws Dn) + Cat.plen ws (Cat.flatAddr ws p, false) := by
  simp [piecePorts, PlusCatalogue.pLen]

theorem getD_of_ext {ws : WordProgram} {s₁ more : WordProgram} (hw : ws = s₁ ++ more) {i : ℕ} (hi : i < s₁.length) :
    ws.getD i .empty = s₁.getD i .empty := by
  subst hw; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem nodup_cons_new {L : List ℕ} {c : ℕ} (h : L.Nodup) (hc : ∀ x ∈ L, x < c) : (c :: L).Nodup :=
  List.nodup_cons.mpr ⟨fun hm => by have := hc c hm; omega, h⟩


theorem split_unique_of_not_mem {α : Type} {q : α} : ∀ {A B A' B' : List α}, q ∉ A → q ∉ A' →
    A ++ q :: B = A' ++ q :: B' → A = A'
  | [], B, [], B', _, _, _ => rfl
  | [], B, a :: A', B', _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | a :: A, B, [], B', h, _, h'' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h''
    exact absurd (h''.1 ▸ List.mem_cons_self) h
  | a :: A, B, a' :: A', B', h, h', h'' => by
    simp only [List.cons_append, List.cons.injEq] at h''
    rw [h''.1, split_unique_of_not_mem (fun hm => h (List.mem_cons_of_mem _ hm)) (fun hm => h' (List.mem_cons_of_mem _ hm)) h''.2]

theorem piecePorts_split {ws : WordProgram} {Dn : List ℕ} {L₀ R₀ : List (ℕ × Bool)} {w : ℕ × Bool}
    (h : piecePorts Cat ws Dn = L₀ ++ w :: R₀) :
    ∃ D₁ p D₂, Dn = D₁ ++ p :: D₂ ∧ L₀ = piecePorts Cat ws D₁ ∧ w = (Cat.flatAddr ws p, false) := by
  obtain ⟨D₁, D, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨p, D₂, rfl, h3, -⟩ := List.map_eq_cons_iff.mp h2
  exact ⟨D₁, p, D₂, rfl, h1.symm, h3.symm⟩

variable (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws)
include hF hB

theorem plen_cat {c a p : ℕ} (hc : c < ws.length) (h : ws.getD c .empty = .cat a p) :
    Cat.plen ws (Cat.flatAddr ws c, false) = Cat.plen ws (Cat.flatAddr ws a, false) + Cat.plen ws (Cat.flatAddr ws p, false) := by
  obtain ⟨ha, hp⟩ := getD_lt_of_backward hB hc h
  rw [plen_eq, plen_eq, plen_eq]
  simp only
  rw [Cat.word_flatAddr ws c hc, Cat.word_flatAddr ws a (by omega), Cat.word_flatAddr ws p (by omega),
    word_cat_read h ha hp, List.flatMap_append, List.length_append]

/-- **One concatenation more.** -/
theorem pieceChar_cat {q c a p : ℕ} (hq : q < ws.length) (hc : c < ws.length)
    (h : ws.getD c .empty = .cat a p) {Dn C : List ℕ}
    (hlen : Cat.plen ws (Cat.flatAddr ws a, false) = Cat.pLen ws (piecePorts Cat ws Dn))
    (ih : PieceChar Cat ws q a Dn C) : PieceChar Cat ws q c (Dn ++ [p]) (C ++ [c]) := by
  intro kd
  rw [(hF ws hB c hc q hq).1 a p h]
  have hla : ((Cat.plusProgram ws).word (Cat.flatAddr ws a)).length = Cat.pLen ws (piecePorts Cat ws Dn) := by
    rw [← hlen, plen_eq]
  rw [hla]
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_map]
  have hpp : piecePorts Cat ws (Dn ++ [p]) = piecePorts Cat ws Dn ++ [(Cat.flatAddr ws p, false)] := by
    simp [piecePorts]
  constructor
  · rintro ((⟨hcq, rfl⟩ | hk) | ⟨kd', hk', rfl⟩)
    · exact .inl ⟨.inr hcq.symm, rfl⟩
    · rcases (ih kd).mp hk with ⟨hC, rfl⟩ | ⟨L₀, w, R₀, kd', hW, hk', rfl⟩
      · exact .inl ⟨.inl hC, rfl⟩
      · exact .inr ⟨L₀, w, R₀ ++ [(Cat.flatAddr ws p, false)], kd', by rw [hpp, hW]; simp, hk', rfl⟩
    · exact .inr ⟨piecePorts Cat ws Dn, _, [], kd', by rw [hpp], hk', by simp; omega⟩
  · rintro (⟨hC | hC, rfl⟩ | ⟨L₀, w, R₀, kd', hW, hk', rfl⟩)
    · exact .inl (.inr ((ih (0, false)).mpr (.inl ⟨hC, rfl⟩)))
    · exact .inl (.inl ⟨hC.symm, rfl⟩)
    · rw [hpp] at hW
      rcases snoc_split hW with ⟨R, hR, -⟩ | ⟨rfl, rfl, -⟩
      · exact .inl (.inr ((ih _).mpr (.inr ⟨L₀, w, R, kd', hR, hk', rfl⟩)))
      · exact .inr ⟨kd', hk', by simp; omega⟩

/-! ## Along the writing of the pieces -/

variable (Cat) in
/-- **The invariant of the writing of the pieces**, read in the program `ws` extending it, with the old nodes below
`n₀`: the accumulated node has the occurrences of the pieces `Dn` and of the concatenations `C`, as many letters as
the pieces, the concatenations and the new pieces are new and written once, and every piece is old or the dual of an
old node. -/
structure FoldInv (ws : WordProgram) (n₀ : ℕ) (s : WordProgram × ℕ) (Dn C : List ℕ) : Prop where
  base : n₀ ≤ s.1.length
  acc : s.2 < s.1.length
  plen : Cat.plen ws (Cat.flatAddr ws s.2, false) = Cat.pLen ws (piecePorts Cat ws Dn)
  cLt : ∀ c ∈ C, n₀ ≤ c ∧ c < s.1.length
  dLt : ∀ p ∈ Dn, p < s.1.length
  nodup : (C ++ Dn.filter fun p => decide (n₀ ≤ p)).Nodup
  kinds : ∀ p ∈ Dn, p < n₀ ∨ ∃ x, x < n₀ ∧ ws.getD p .empty = .dual x
  char : ∀ q < ws.length, PieceChar Cat ws q s.2 Dn C

/-- **The invariant through the writing of the further pieces.** -/
theorem foldInv_foldl {n₀ : ℕ} : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ) (Dn C : List ℕ),
    (∃ more, ws = (ps.foldl writePiece s).1 ++ more) → (∀ x ∈ ps, x.1 < n₀) → FoldInv Cat ws n₀ s Dn C →
    ∃ C', FoldInv Cat ws n₀ (ps.foldl writePiece s) (Dn ++ pieceNodesFrom s.1.length ps) (C ++ C')
  | [], s, Dn, C, _, _, h => ⟨[], by simpa [pieceNodesFrom] using h⟩
  | x :: ps, s, Dn, C, ⟨more, hw⟩, hps, I => by
    have hx : x.1 < n₀ := hps x List.mem_cons_self
    obtain ⟨m, hm⟩ := foldl_writePiece_extends ps (writePiece s x)
    rw [List.foldl_cons, hm] at hw
    have hrest : ∃ more, ws = (ps.foldl writePiece (writePiece s x)).1 ++ more := ⟨more, by rw [hm, hw]⟩
    have hps' : ∀ y ∈ ps, y.1 < n₀ := fun y hy => hps y (List.mem_cons_of_mem _ hy)
    have hfil : ∀ l : List ℕ, (∀ p ∈ l, p < s.1.length) → ∀ p ∈ l.filter (fun p => decide (n₀ ≤ p)), p < s.1.length :=
      fun l hl p hp => hl p (List.mem_filter.mp hp).1
    have hold : ∀ y ∈ C ++ Dn.filter (fun p => decide (n₀ ≤ p)), y < s.1.length := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (I.cLt y hy).2
      · exact hfil Dn I.dLt y hy
    cases hx2 : x.2 with
    | false =>
      have hs' : writePiece s x = (s.1 ++ [.cat s.2 x.1], s.1.length) := by simp [writePiece, hx2]
      rw [List.foldl_cons, hs']
      rw [hs'] at hw hrest
      have hlen : s.1.length < ws.length := by rw [hw]; simp
      have hg : ws.getD s.1.length .empty = .cat s.2 x.1 := by
        rw [getD_of_ext hw (by simp)]; simp
      have I' : FoldInv Cat ws n₀ (s.1 ++ [.cat s.2 x.1], s.1.length) (Dn ++ [x.1]) (C ++ [s.1.length]) := by
        refine ⟨by simp; have := I.base; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [plen_cat hF hB hlen hg, I.plen, pLen_piecePorts_snoc]
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · have := I.cLt c hc; simp; omega
          · simp at hc; subst hc; exact ⟨I.base, by simp⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have := I.dLt p hp; simp; omega
          · simp at hp; subst hp; have := I.base; simp; omega
        · rw [List.filter_append, List.filter_singleton, show decide (n₀ ≤ x.1) = false by simp; omega]
          try simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, cond_false]
          have hp : (C ++ [s.1.length] ++ Dn.filter fun p => decide (n₀ ≤ p)).Perm
              (s.1.length :: (C ++ Dn.filter fun p => decide (n₀ ≤ p))) := by
            simpa using (List.perm_middle (a := s.1.length) (l₁ := C) (l₂ := Dn.filter fun p => decide (n₀ ≤ p)))
          exact hp.nodup_iff.mpr (nodup_cons_new I.nodup hold)
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases I.kinds p hp with h | ⟨y, hy, hd⟩
            · exact .inl h
            · exact .inr ⟨y, hy, hd⟩
          · simp at hp; subst hp; exact .inl hx
        · intro q hq
          exact pieceChar_cat hF hB hq hlen hg I.plen (I.char q hq)
      obtain ⟨C', hC'⟩ := foldInv_foldl ps _ _ _ hrest hps' I'
      refine ⟨[s.1.length] ++ C', ?_⟩
      have e1 : pieceNodesFrom s.1.length (x :: ps) = x.1 :: pieceNodesFrom (s.1.length + 1) ps := by
        simp [pieceNodesFrom, hx2]
      rw [e1]
      simpa [List.append_assoc] using hC'
    | true =>
      have hs' : writePiece s x = (s.1 ++ [.dual x.1, .cat s.2 s.1.length], s.1.length + 1) := by
        simp [writePiece, hx2]
      rw [List.foldl_cons, hs']
      rw [hs'] at hw hrest
      have hlen : s.1.length + 1 < ws.length := by rw [hw]; simp
      have hgd : ws.getD s.1.length .empty = .dual x.1 := by
        rw [getD_of_ext hw (by simp)]; simp
      have hg : ws.getD (s.1.length + 1) .empty = .cat s.2 s.1.length := by
        rw [getD_of_ext hw (by simp)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      have I' : FoldInv Cat ws n₀ (s.1 ++ [.dual x.1, .cat s.2 s.1.length], s.1.length + 1) (Dn ++ [s.1.length])
          (C ++ [s.1.length + 1]) := by
        refine ⟨by simp; have := I.base; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [plen_cat hF hB hlen hg, I.plen, pLen_piecePorts_snoc]
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · have := I.cLt c hc; simp; omega
          · simp at hc; subst hc; have := I.base; simp; omega
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have := I.dLt p hp; simp; omega
          · simp at hp; subst hp; simp
        · rw [List.filter_append, List.filter_singleton, show decide (n₀ ≤ s.1.length) = true by simp; exact I.base]
          try simp only [↓reduceIte, cond_true]
          have hp : (C ++ [s.1.length + 1] ++ ((Dn.filter fun p => decide (n₀ ≤ p)) ++ [s.1.length])).Perm
              ((s.1.length + 1) :: s.1.length :: (C ++ Dn.filter fun p => decide (n₀ ≤ p))) := by
            have h1 := List.perm_middle (a := s.1.length + 1) (l₁ := C)
              (l₂ := (Dn.filter fun p => decide (n₀ ≤ p)) ++ [s.1.length])
            have h2 : (C ++ ((Dn.filter fun p => decide (n₀ ≤ p)) ++ [s.1.length])).Perm
                (s.1.length :: (C ++ Dn.filter fun p => decide (n₀ ≤ p))) := by
              rw [← List.append_assoc]; exact List.perm_append_singleton _ _
            simpa using h1.trans (h2.cons _)
          refine hp.nodup_iff.mpr (nodup_cons_new (nodup_cons_new I.nodup hold) ?_)
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := hold y hy; omega
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases I.kinds p hp with h | ⟨y, hy, hd⟩
            · exact .inl h
            · exact .inr ⟨y, hy, hd⟩
          · simp at hp; subst hp; exact .inr ⟨x.1, hx, hgd⟩
        · intro q hq
          exact pieceChar_cat hF hB hq hlen hg I.plen (I.char q hq)
      obtain ⟨C', hC'⟩ := foldInv_foldl ps _ _ _ hrest hps' I'
      refine ⟨[s.1.length + 1] ++ C', ?_⟩
      have e1 : pieceNodesFrom s.1.length (x :: ps) = s.1.length :: pieceNodesFrom (s.1.length + 2) ps := by
        simp [pieceNodesFrom, hx2]
      rw [e1]
      simpa [List.append_assoc] using hC'

/-- **The invariant after the first piece.** -/
theorem writePieces_foldInv {ws₀ : WordProgram} {ps : List (ℕ × Bool)} (hne : ps ≠ [])
    (hB₀ : Backward ws₀) (hlt : ∀ x ∈ ps, x.1 < ws₀.length) (hext : ∃ more, ws = (writePieces ws₀ ps).1 ++ more) :
    ∃ C, FoldInv Cat ws ws₀.length (writePieces ws₀ ps) (pieceNodes ws₀ ps) C := by
  match ps, hne with
  | x :: ps, _ =>
    have hx := hlt x List.mem_cons_self
    obtain ⟨-, -, f₃, -, f₅⟩ := firstPiece_spec hB₀ x hx
    obtain ⟨more, hw⟩ := hext
    obtain ⟨m, hm⟩ := foldl_writePiece_extends ps (firstPiece ws₀ x)
    have hw' : ws = (firstPiece ws₀ x).1 ++ (m ++ more) := by
      rw [hw]; show (ps.foldl writePiece (firstPiece ws₀ x)).1 ++ more = _; rw [hm, List.append_assoc]
    have I : FoldInv Cat ws ws₀.length (firstPiece ws₀ x) [(firstPiece ws₀ x).2] [] := by
      refine ⟨by rw [f₅]; omega, f₃, by simp [piecePorts, PlusCatalogue.pLen], by simp, ?_, ?_, ?_,
        fun q _ => pieceChar_single ws q _⟩
      · intro p hp; simp at hp; subst hp; exact f₃
      · cases h : decide (ws₀.length ≤ (firstPiece ws₀ x).2) <;> simp [List.filter_singleton, h]
      · intro p hp
        simp at hp; subst hp
        cases hx2 : x.2 with
        | false => left; simp [firstPiece, hx2]; exact hx
        | true =>
          right
          refine ⟨x.1, hx, ?_⟩
          have e : (firstPiece ws₀ x) = (ws₀ ++ [.dual x.1], ws₀.length) := by simp [firstPiece, hx2]
          rw [e] at hw' ⊢
          rw [getD_of_ext hw' (by simp)]; simp
    obtain ⟨C', hC'⟩ := foldInv_foldl hF hB ps _ _ _ ⟨more, hw⟩ (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) I
    refine ⟨[] ++ C', ?_⟩
    show FoldInv Cat ws ws₀.length (ps.foldl writePiece (firstPiece ws₀ x)) _ _
    simpa [pieceNodes] using hC'

omit hF hB in
/-- **An occurrence in a piece is one in the string of the pieces**, moved by the letters of the pieces before it. -/
theorem FoldInv.occ_Y {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} (I : FoldInv Cat ws n₀ s Dn C) {q : ℕ}
    (hq : q < ws.length) {L₀ R₀ : List (ℕ × Bool)} {w : ℕ × Bool} (hW : piecePorts Cat ws Dn = L₀ ++ w :: R₀)
    {kd' : ℕ × Bool} (hk : kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w) :
    (Cat.pLen ws L₀ + kd'.1, kd'.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false) :=
  (I.char q hq _).mpr (.inr ⟨L₀, w, R₀, kd', hW, hk, rfl⟩)

omit hF hB in
/-- **An occurrence of an old node in the string of the pieces is one in a piece.** -/
theorem FoldInv.occ_pieces {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} (I : FoldInv Cat ws n₀ s Dn C) {q : ℕ}
    (hq : q < ws.length) (hold : q < n₀) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false)) :
    ∃ L₀ w R₀ kd', piecePorts Cat ws Dn = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w ∧ kd = (Cat.pLen ws L₀ + kd'.1, kd'.2) := by
  rcases (I.char q hq kd).mp hk with ⟨hC, -⟩ | h
  · have := (I.cLt q hC).1; omega
  · exact h

/-- **A new node occurs in a piece only as the piece itself.** -/
theorem FoldInv.piece_new {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} (I : FoldInv Cat ws n₀ s Dn C)
    (hle : s.1.length ≤ ws.length) {q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q) {p : ℕ} (hp : p ∈ Dn)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, false)) :
    p = q ∧ kd = (0, false) := by
  have hpl : p < ws.length := by have := I.dLt p hp; omega
  rcases I.kinds p hp with h | ⟨x, hx, hd⟩
  · rw [portOccs_of_lt _ ((hF ws hB p hpl q hq).2.2 (by omega))] at hk; simp at hk
  · rw [(hF ws hB p hpl q hq).2.1 x hd] at hk
    have hxl : x < ws.length := by omega
    rw [portOccs_of_lt (p := (Cat.flatAddr ws x, true)) _ ((hF ws hB x hxl q hq).2.2 (by omega))] at hk
    simp only [List.append_nil, List.mem_ite_nil_right, List.mem_singleton] at hk
    exact hk

/-- **A new node occurs in the string of the pieces at most once.** -/
theorem FoldInv.occ_new_unique {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} (I : FoldInv Cat ws n₀ s Dn C)
    (hle : s.1.length ≤ ws.length) {q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q) {kd kd' : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false))
    (hk' : kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false)) : kd = kd' := by
  -- the occurrences are the concatenation `q` at the start, or the piece `q` at its place
  have shape : ∀ {k : ℕ × Bool}, k ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false) →
      (q ∈ C ∧ k = (0, false)) ∨ ∃ D₁ D₂, Dn = D₁ ++ q :: D₂ ∧ k = (Cat.pLen ws (piecePorts Cat ws D₁), false) := by
    intro k hk
    rcases (I.char q hq k).mp hk with h | ⟨L₀, w, R₀, k', hW, hk', rfl⟩
    · exact .inl h
    · obtain ⟨D₁, p, D₂, hD, rfl, rfl⟩ := piecePorts_split hW
      obtain ⟨rfl, rfl⟩ := I.piece_new hF hB hle hq hnew (by rw [hD]; simp) hk'
      exact .inr ⟨D₁, D₂, hD, by simp⟩
  have hnd := I.nodup
  have notC : ∀ D₁ D₂, Dn = D₁ ++ q :: D₂ → q ∉ C := by
    intro D₁ D₂ hD hC
    have hf : q ∈ Dn.filter fun p => decide (n₀ ≤ p) := List.mem_filter.mpr ⟨by rw [hD]; simp, by simpa using hnew⟩
    exact (List.nodup_append.mp hnd).2.2 q hC q hf rfl
  have notD : ∀ D₁ D₂, Dn = D₁ ++ q :: D₂ → q ∉ D₁ := by
    intro D₁ D₂ hD hm
    have hnd' := (List.nodup_append.mp hnd).2.1
    rw [hD, List.filter_append, List.filter_cons, if_pos (by simpa using hnew)] at hnd'
    have h1 : q ∈ D₁.filter fun p => decide (n₀ ≤ p) := List.mem_filter.mpr ⟨hm, by simpa using hnew⟩
    exact (List.nodup_append.mp hnd').2.2 q h1 q List.mem_cons_self rfl
  rcases shape hk with ⟨hC, rfl⟩ | ⟨D₁, D₂, hD, rfl⟩ <;> rcases shape hk' with ⟨hC', rfl⟩ | ⟨D₁', D₂', hD', rfl⟩
  · rfl
  · exact absurd hC (notC _ _ hD')
  · exact absurd hC' (notC _ _ hD)
  · rw [split_unique_of_not_mem (notD _ _ hD) (notD _ _ hD') (hD.symm.trans hD')]

end SymPlGH.Paper.Section14Record
