module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceOccs
public import SymPlGH.Paper.Section14RecordMoveShadedStringPieces
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The occurrences in a written string (Lemma 14.40, the occurrences at the new crossings)

The node of the string of a list of items written by `pushAll` is the piece of the first item concatenated with the
string of the others. In the expansion of a program extending it (`Cat.FlatCat`), the occurrences of a node in the
string are those in the pieces (`pushAllPieces`), each moved by the letters of the pieces before it, and the
concatenations written, each at its own offset (`StrChar`): the written string keeps the invariant of its writing
(`StrInv`, `pushAll_strInv`). So an occurrence in a piece is one in the string (`StrInv.occ_Y`), an occurrence of a
node of the program before the string is one in a piece (`StrInv.occ_pieces`), and a node written for the string
occurs in it at most once (`StrInv.occ_new_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The occurrences of `q` in the node `a` are those in the pieces `Dn`, moved, and those of the concatenations
`C`, each at its offset.** -/
def StrChar (ws : WordProgram) (q a : ℕ) (Dn C : List ℕ) (off : ℕ → ℕ) : Prop :=
  ∀ kd, kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) ↔
    (q ∈ C ∧ kd = (off q, false)) ∨ ∃ L₀ w R₀ kd', piecePorts Cat ws Dn = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w ∧ kd = (Cat.pLen ws L₀ + kd'.1, kd'.2)

/-- **The invariant of the writing of a string**, read in the program `ws` extending it, with the old nodes below
`n₀`: the string has the occurrences of the pieces `Dn` and of the concatenations `C`, as many letters as the pieces,
the concatenations and the new pieces are new and written once, and every piece is old or the dual of an old node. -/
structure StrInv (ws : WordProgram) (n₀ : ℕ) (s : WordProgram × ℕ) (Dn C : List ℕ) (off : ℕ → ℕ) : Prop where
  base : n₀ ≤ s.1.length
  acc : s.2 < s.1.length
  plen : Cat.plen ws (Cat.flatAddr ws s.2, false) = Cat.pLen ws (piecePorts Cat ws Dn)
  cLt : ∀ c ∈ C, n₀ ≤ c ∧ c < s.1.length
  dLt : ∀ p ∈ Dn, p < s.1.length
  nodup : (C ++ Dn.filter fun p => decide (n₀ ≤ p)).Nodup
  kinds : ∀ p ∈ Dn, p < n₀ ∨ ∃ x, x < n₀ ∧ ws.getD p .empty = .dual x
  char : ∀ q < ws.length, StrChar Cat ws q s.2 Dn C off

variable {Cat}

theorem strChar_single (ws : WordProgram) (q a : ℕ) (off : ℕ → ℕ) : StrChar Cat ws q a [a] [] off := by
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

theorem plen_piecePorts_cons {ws : WordProgram} (Dn : List ℕ) (a : ℕ) :
    Cat.pLen ws (piecePorts Cat ws (a :: Dn)) =
      Cat.plen ws (Cat.flatAddr ws a, false) + Cat.pLen ws (piecePorts Cat ws Dn) := by
  simp [piecePorts, PlusCatalogue.pLen]

section Write

variable (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws)
include hF hB

/-- **One piece more in front**: the concatenation `c` of the piece `a` and the string `p`; the concatenations of
`p` move by the letters of `a`. -/
theorem strChar_cons {q c a p : ℕ} (hq : q < ws.length) (hc : c < ws.length)
    (h : ws.getD c .empty = .cat a p) {Dn C : List ℕ} {off : ℕ → ℕ} (hcC : c ∉ C)
    (ih : StrChar Cat ws q p Dn C off) :
    StrChar Cat ws q c (a :: Dn) (c :: C)
      (fun x => if x = c then 0 else Cat.plen ws (Cat.flatAddr ws a, false) + off x) := by
  intro kd
  rw [(hF ws hB c hc q hq).1 a p h]
  have hpp : piecePorts Cat ws (a :: Dn) = (Cat.flatAddr ws a, false) :: piecePorts Cat ws Dn := by
    simp [piecePorts]
  have hla : ((Cat.plusProgram ws).word (Cat.flatAddr ws a)).length = Cat.plen ws (Cat.flatAddr ws a, false) := by
    rw [plen_eq]
  rw [hla]
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_map]
  constructor
  · rintro ((⟨hcq, rfl⟩ | hk) | ⟨kd', hk', rfl⟩)
    · subst hcq; exact .inl ⟨List.mem_cons_self, by simp⟩
    · exact .inr ⟨[], _, piecePorts Cat ws Dn, kd, by rw [hpp]; rfl, hk, by simp [PlusCatalogue.pLen]⟩
    · rcases (ih kd').mp hk' with ⟨hC, rfl⟩ | ⟨L₀, w, R₀, kd'', hW, hk'', rfl⟩
      · have hqc : q ≠ c := fun e => hcC (e ▸ hC)
        exact .inl ⟨List.mem_cons_of_mem _ hC, by simp [hqc]; omega⟩
      · refine .inr ⟨(Cat.flatAddr ws a, false) :: L₀, w, R₀, kd'', by rw [hpp, hW]; rfl, hk'', ?_⟩
        simp [PlusCatalogue.pLen]; omega
  · rintro (⟨hC, rfl⟩ | ⟨L₀, w, R₀, kd', hW, hk, rfl⟩)
    · rcases List.mem_cons.mp hC with hC | hC
      · subst hC; exact .inl (.inl ⟨rfl, by simp⟩)
      · have hqc : q ≠ c := fun e => hcC (e ▸ hC)
        have h' := (ih (off q, false)).mpr (.inl ⟨hC, rfl⟩)
        exact .inr ⟨(off q, false), h', by simp [hqc]; omega⟩
    · rw [hpp] at hW
      cases L₀ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hW
        obtain ⟨rfl, -⟩ := hW
        exact .inl (.inr (by simpa [PlusCatalogue.pLen] using hk))
      | cons b L₀ =>
        simp only [List.cons_append, List.cons.injEq] at hW
        obtain ⟨rfl, hW⟩ := hW
        refine .inr ⟨(Cat.pLen ws L₀ + kd'.1, kd'.2), (ih _).mpr (.inr ⟨L₀, w, R₀, kd', hW, hk, rfl⟩), ?_⟩
        simp [PlusCatalogue.pLen]; omega

/-- **The written string keeps the invariant of its writing**, read in a program `ws` extending it, with the nodes
of the program before the string old. -/
theorem pushAll_strInv {ws₀ : WordProgram} (hB₀ : Backward ws₀) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws₀.length) → (∃ more, ws = (pushAll ws₀ l).2 ++ more) →
      ∀ Pn, (pushAll ws₀ l).1 = some Pn →
      ∃ C off, StrInv Cat ws ws₀.length ((pushAll ws₀ l).2, Pn) (pushAllPieces ws₀ l) C off
  | [], _, _, Pn, hP => by simp [pushAll] at hP
  | x :: xs, hl, ⟨more, hw⟩, Pn, hP => by
    have hxs : ∀ y ∈ xs, y.1 < ws₀.length := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < ws₀.length := hl x List.mem_cons_self
    obtain ⟨⟨m, hm⟩, hB₁, hacc, -, -⟩ := pushAll_spec hB₀ xs hxs
    set w₁ := (pushAll ws₀ xs).2 with hw₁
    have hlen₁ : ws₀.length ≤ w₁.length := by rw [hm, List.length_append]; omega
    simp only [pushAll, Option.some.injEq] at hP hw ⊢
    rw [← hw₁] at hP hw ⊢
    obtain ⟨p, inv⟩ := x
    simp only at hx hP hw ⊢
    rw [pushAllPieces_cons]
    simp only
    cases hacc' : (pushAll ws₀ xs).1 with
    | none =>
      have hxs0 : xs = [] := pushAll_none_iff ws₀ xs hacc'
      subst hxs0
      have hw₁0 : w₁ = ws₀ := by rw [hw₁]; rfl
      have e2 : (pushAll ws₀ []).2 = ws₀ := rfl
      clear_value w₁
      subst hw₁0
      simp only [e2, pushAllPieces_nil] at *
      cases inv with
      | false =>
        simp only [pushNodeS, hacc'] at hP hw ⊢
        subst hP
        refine ⟨[], fun _ => 0, ⟨by simp, by simpa using hx, ?_, by simp, by simpa using hx, ?_, ?_, ?_⟩⟩
        · simp [piecePorts, PlusCatalogue.pLen]
        · simp [Nat.not_le.mpr hx]
        · intro y hy
          simp at hy
          subst hy
          exact .inl hx
        · intro q hq
          simpa using strChar_single (Cat := Cat) ws q p (fun _ => 0)
      | true =>
        simp only [pushNodeS, hacc'] at hP hw ⊢
        subst hP
        have hgd : ws.getD w₁.length .empty = .dual p := by
          rw [getD_of_ext hw (by simp)]; simp
        refine ⟨[], fun _ => 0, ⟨by simp, by simp, ?_, by simp, by simp, by simp, ?_, ?_⟩⟩
        · simp [piecePorts, PlusCatalogue.pLen]
        · intro y hy
          simp at hy
          subst hy
          exact .inr ⟨p, hx, hgd⟩
        · intro q hq
          simpa using strChar_single (Cat := Cat) ws q w₁.length (fun _ => 0)
    | some P' =>
      have hP'l : P' < w₁.length := hacc P' hacc'
      cases inv with
      | false =>
        simp only [pushNodeS, hacc', Bool.false_eq_true, ite_false, ← hw₁] at hP hw ⊢
        subst hP
        have hlen : w₁.length < ws.length := by rw [hw]; simp
        have hg : ws.getD w₁.length .empty = .cat p P' := by
          rw [getD_of_ext hw (by simp)]; simp
        obtain ⟨C, off, I⟩ := pushAll_strInv hB₀ xs hxs ⟨[.cat p P'] ++ more, by rw [hw, hw₁]; simp⟩ P' hacc'
        rw [← hw₁] at I
        have hcC : w₁.length ∉ C := fun hm => by have := (I.cLt _ hm).2; simp only at this; omega
        refine ⟨w₁.length :: C,
          fun x => if x = w₁.length then 0 else Cat.plen ws (Cat.flatAddr ws p, false) + off x, ⟨by simp; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [plen_cat hF hB hlen hg, I.plen, plen_piecePorts_cons]
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨hlen₁, by simp⟩
          · have := I.cLt c hc; simp only at this; exact ⟨this.1, by simp; omega⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp; omega
          · have := I.dLt y hy; simp only at this; simp; omega
        · have hfil : (p :: pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y)) =
              (pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y)) := by
            rw [List.filter_cons_of_neg (by simp; omega)]
          rw [hfil, List.cons_append]
          refine nodup_cons_new I.nodup fun y hy => ?_
          rcases List.mem_append.mp hy with hy | hy
          · exact (I.cLt y hy).2
          · exact I.dLt y (List.mem_filter.mp hy).1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inl hx
          · exact I.kinds y hy
        · intro q hq
          exact strChar_cons hF hB hq hlen hg hcC (I.char q hq)
      | true =>
        simp only [pushNodeS, hacc', ite_true, ← hw₁] at hP hw ⊢
        subst hP
        have hlen : w₁.length + 1 < ws.length := by rw [hw]; simp
        have hgd : ws.getD w₁.length .empty = .dual p := by
          rw [getD_of_ext hw (by simp)]; simp
        have hg : ws.getD (w₁.length + 1) .empty = .cat w₁.length P' := by
          rw [getD_of_ext hw (by simp)]
          simp [List.getD_eq_getElem?_getD]
        obtain ⟨C, off, I⟩ := pushAll_strInv hB₀ xs hxs ⟨[.dual p, .cat w₁.length P'] ++ more, by rw [hw, hw₁]; simp⟩
          P' hacc'
        rw [← hw₁] at I
        have hcC : w₁.length + 1 ∉ C := fun hm => by have := (I.cLt _ hm).2; simp only at this; omega
        refine ⟨(w₁.length + 1) :: C,
          fun x => if x = w₁.length + 1 then 0 else Cat.plen ws (Cat.flatAddr ws w₁.length, false) + off x, ⟨by simp; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [plen_cat hF hB hlen hg, I.plen, plen_piecePorts_cons]
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨by omega, by simp⟩
          · have := I.cLt c hc; simp only at this; exact ⟨this.1, by simp; omega⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp
          · have := I.dLt y hy; simp only at this; simp; omega
        · have hfil : (w₁.length :: pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y)) =
              w₁.length :: (pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y)) := by
            rw [List.filter_cons_of_pos (by simp; omega)]
          rw [hfil]
          have hold : ∀ y ∈ C ++ (pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y)), y < w₁.length :=
            fun y hy => by
              rcases List.mem_append.mp hy with hy | hy
              · exact (I.cLt y hy).2
              · exact I.dLt y (List.mem_filter.mp hy).1
          have hp : ((w₁.length + 1) :: C ++ w₁.length ::
              (pushAllPieces ws₀ xs).filter (fun y => decide (ws₀.length ≤ y))).Perm
              ((w₁.length + 1) :: w₁.length :: (C ++ (pushAllPieces ws₀ xs).filter
                (fun y => decide (ws₀.length ≤ y)))) := by
            simp only [List.cons_append]
            exact (List.perm_middle).cons _
          refine hp.nodup_iff.mpr (nodup_cons_new (nodup_cons_new I.nodup hold) ?_)
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := hold y hy; omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inr ⟨p, hx, hgd⟩
          · exact I.kinds y hy
        · intro q hq
          exact strChar_cons hF hB hq hlen hg hcC (I.char q hq)

/-- **A new node occurs in a piece only as the piece itself.** -/
theorem StrInv.piece_new {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} {off : ℕ → ℕ}
    (I : StrInv Cat ws n₀ s Dn C off) (hle : s.1.length ≤ ws.length) {q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q)
    {p : ℕ} (hp : p ∈ Dn) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, false)) :
    p = q ∧ kd = (0, false) := by
  have hpl : p < ws.length := by have := I.dLt p hp; omega
  rcases I.kinds p hp with h | ⟨x, hx, hd⟩
  · rw [portOccs_of_lt _ ((hF ws hB p hpl q hq).2.2 (by omega))] at hk; simp at hk
  · rw [(hF ws hB p hpl q hq).2.1 x hd] at hk
    have hxl : x < ws.length := by omega
    rw [portOccs_of_lt (p := (Cat.flatAddr ws x, true)) _ ((hF ws hB x hxl q hq).2.2 (by omega))] at hk
    simp only [List.append_nil, List.mem_ite_nil_right, List.mem_singleton] at hk
    exact hk

/-- **A new node occurs in the written string at most once.** -/
theorem StrInv.occ_new_unique {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} {off : ℕ → ℕ}
    (I : StrInv Cat ws n₀ s Dn C off) (hle : s.1.length ≤ ws.length) {q : ℕ} (hq : q < ws.length) (hnew : n₀ ≤ q)
    {kd kd' : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false))
    (hk' : kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false)) : kd = kd' := by
  have shape : ∀ {k : ℕ × Bool}, k ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false) →
      (q ∈ C ∧ k = (off q, false)) ∨ ∃ D₁ D₂, Dn = D₁ ++ q :: D₂ ∧ k = (Cat.pLen ws (piecePorts Cat ws D₁), false) := by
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
    rw [hD, List.filter_append, List.filter_cons_of_pos (by simpa using hnew)] at hnd'
    have h1 : q ∈ D₁.filter fun p => decide (n₀ ≤ p) := List.mem_filter.mpr ⟨hm, by simpa using hnew⟩
    exact (List.nodup_append.mp hnd').2.2 q h1 q List.mem_cons_self rfl
  rcases shape hk with ⟨hC, rfl⟩ | ⟨D₁, D₂, hD, rfl⟩ <;> rcases shape hk' with ⟨hC', rfl⟩ | ⟨D₁', D₂', hD', rfl⟩
  · rfl
  · exact absurd hC (notC _ _ hD')
  · exact absurd hC' (notC _ _ hD)
  · rw [split_unique_of_not_mem (notD _ _ hD) (notD _ _ hD') (hD.symm.trans hD')]

end Write

/-- **An occurrence in a piece is one in the written string**, moved by the letters of the pieces before it. -/
theorem StrInv.occ_Y {ws : WordProgram} {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} {off : ℕ → ℕ}
    (I : StrInv Cat ws n₀ s Dn C off) {q : ℕ} (hq : q < ws.length) {L₀ R₀ : List (ℕ × Bool)} {w : ℕ × Bool}
    (hW : piecePorts Cat ws Dn = L₀ ++ w :: R₀) {kd' : ℕ × Bool}
    (hk : kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w) :
    (Cat.pLen ws L₀ + kd'.1, kd'.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false) :=
  (I.char q hq _).mpr (.inr ⟨L₀, w, R₀, kd', hW, hk, rfl⟩)

/-- **An occurrence of an old node in the written string is one in a piece.** -/
theorem StrInv.occ_pieces {ws : WordProgram} {n₀ : ℕ} {s : WordProgram × ℕ} {Dn C : List ℕ} {off : ℕ → ℕ}
    (I : StrInv Cat ws n₀ s Dn C off) {q : ℕ} (hq : q < ws.length) (hold : q < n₀) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws s.2, false)) :
    ∃ L₀ w R₀ kd', piecePorts Cat ws Dn = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w ∧ kd = (Cat.pLen ws L₀ + kd'.1, kd'.2) := by
  rcases (I.char q hq kd).mp hk with ⟨hC, -⟩ | h
  · have := (I.cLt q hC).1; omega
  · exact h

end SymPlGH.Paper.Section14Record
