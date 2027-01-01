module

public import SymPlGH.Even.Direct.Compile.CompileNodeExpr
public import SymPlGH.Even.Direct.RecordWordBridge

/-!
# The words around the strand starts

Lemmas 14.23 and 14.34 (a cut descends one path of
the current program and writes the two pieces at each node of it). A strand start is a letter
position `k` of the word of a ribbon. The labelled word program is extended by cuts
(`DecoProgram.piece`): the prefix before the letter, the letter, and the suffix after it, each copied
to a fresh address (`cutStart`, `cutStarts`). The new nodes are appended, so every earlier address
keeps its word (`cutStarts_extends`), and the three words of every start concatenate to the word of
its ribbon (`cutStarts_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace DecoProgram

/-- Copy the word at `a` to a fresh address (followed by the empty word at `z`). -/
def pushCopy (ps : DecoProgram) (z a : ℕ) : DecoProgram × ℕ := push ps (.cat a z)

/-- Pushing a copy appends a concatenation node. -/
theorem pushCopy_fst (ps : DecoProgram) (z a : ℕ) : (pushCopy ps z a).1 = ps ++ [.cat a z] := rfl

/-- The address of a pushed copy is the old length. -/
theorem pushCopy_snd (ps : DecoProgram) (z a : ℕ) : (pushCopy ps z a).2 = ps.length := rfl

/-- A pushed copy of `a` onto an empty word spells the word of `a`. -/
theorem word_pushCopy (ps : DecoProgram) (z a : ℕ) (hz : word ps z = []) :
    word (pushCopy ps z a).1 (pushCopy ps z a).2 = word ps a := by
  rw [pushCopy_fst, pushCopy_snd, word_push]
  simp [DecoNode.read, hz]

end DecoProgram

/-- **The cuts at a strand start** `k` of the word at `A`: the prefix, the letter and the suffix, each at
a fresh address. -/
def cutStart (z : ℕ) (ps : DecoProgram) (A k : ℕ) : DecoProgram × (ℕ × ℕ × ℕ) :=
  let p1 := DecoProgram.piece ps A k true
  let c1 := DecoProgram.pushCopy p1.1 z p1.2
  let p2 := DecoProgram.piece c1.1 A (k + 1) false
  let c2 := DecoProgram.pushCopy p2.1 z p2.2
  let p3 := DecoProgram.piece c2.1 A (k + 1) true
  let p4 := DecoProgram.piece p3.1 p3.2 k false
  let c3 := DecoProgram.pushCopy p4.1 z p4.2
  (c3.1,(c1.2,c3.2,c2.2))

/-- Writing a piece extends the program. -/
theorem piece_extends (ps : DecoProgram) (i k : ℕ) (front : Bool) :
    ∃ extra, (DecoProgram.piece ps i k front).1 = ps ++ extra := (DecoProgram.piece_spec ps i k front).1

/-- An extension keeps the words at old addresses. -/
theorem word_extends {ps qs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) {i : ℕ} (hi : i < ps.length) :
    DecoProgram.word qs i = DecoProgram.word ps i := by
  obtain ⟨extra,rfl⟩ := h
  exact DecoProgram.word_append ps extra hi

/-- An extension is at least as long. -/
theorem length_extends {ps qs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) : ps.length ≤ qs.length := by
  obtain ⟨extra,rfl⟩ := h
  simp

/-- Extension of programs is transitive. -/
theorem extends_trans {ps qs rs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) (h' : ∃ extra, rs = qs ++ extra) :
    ∃ extra, rs = ps ++ extra := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨e',rfl⟩ := h'
  exact ⟨e ++ e',by simp⟩

/-- **The cuts at a start extend the program, and their words are the prefix, the letter and the
suffix of the word at `A`.** -/
theorem cutStart_spec (z : ℕ) (ps : DecoProgram) (A k : ℕ) (hz : z < ps.length) (hzw : DecoProgram.word ps z = [])
    (hA : A < ps.length) :
    (∃ extra, (cutStart z ps A k).1 = ps ++ extra) ∧
      (cutStart z ps A k).2.1 < (cutStart z ps A k).1.length ∧
      (cutStart z ps A k).2.2.1 < (cutStart z ps A k).1.length ∧
      (cutStart z ps A k).2.2.2 < (cutStart z ps A k).1.length ∧
      DecoProgram.word (cutStart z ps A k).1 (cutStart z ps A k).2.1 = (DecoProgram.word ps A).take k ∧
      DecoProgram.word (cutStart z ps A k).1 (cutStart z ps A k).2.2.1 =
        ((DecoProgram.word ps A).take (k + 1)).drop k ∧
      DecoProgram.word (cutStart z ps A k).1 (cutStart z ps A k).2.2.2 = (DecoProgram.word ps A).drop (k + 1) := by
  -- the successive programs
  set P1 := DecoProgram.piece ps A k true with hP1
  set C1 := DecoProgram.pushCopy P1.1 z P1.2 with hC1
  set P2 := DecoProgram.piece C1.1 A (k + 1) false with hP2
  set C2 := DecoProgram.pushCopy P2.1 z P2.2 with hC2
  set P3 := DecoProgram.piece C2.1 A (k + 1) true with hP3
  set P4 := DecoProgram.piece P3.1 P3.2 k false with hP4
  set C3 := DecoProgram.pushCopy P4.1 z P4.2 with hC3
  have eP1 : ∃ extra, P1.1 = ps ++ extra := piece_extends _ _ _ _
  have eC1 : ∃ extra, C1.1 = P1.1 ++ extra := ⟨_,DecoProgram.pushCopy_fst _ _ _⟩
  have eP2 : ∃ extra, P2.1 = C1.1 ++ extra := piece_extends _ _ _ _
  have eC2 : ∃ extra, C2.1 = P2.1 ++ extra := ⟨_,DecoProgram.pushCopy_fst _ _ _⟩
  have eP3 : ∃ extra, P3.1 = C2.1 ++ extra := piece_extends _ _ _ _
  have eP4 : ∃ extra, P4.1 = P3.1 ++ extra := piece_extends _ _ _ _
  have eC3 : ∃ extra, C3.1 = P4.1 ++ extra := ⟨_,DecoProgram.pushCopy_fst _ _ _⟩
  have l1 := length_extends eP1
  have l2 := length_extends eC1
  have l3 := length_extends eP2
  have l4 := length_extends eC2
  have l5 := length_extends eP3
  have l6 := length_extends eP4
  have l7 := length_extends eC3
  have lC1 : C1.2 < C1.1.length := by simp [hC1, DecoProgram.pushCopy_fst, DecoProgram.pushCopy_snd]
  have lC2 : C2.2 < C2.1.length := by simp [hC2, DecoProgram.pushCopy_fst, DecoProgram.pushCopy_snd]
  have lC3 : C3.2 < C3.1.length := by simp [hC3, DecoProgram.pushCopy_fst, DecoProgram.pushCopy_snd]
  -- the empty word at `z` and the word at `A` stay
  have zw : ∀ qs : DecoProgram, (∃ extra, qs = ps ++ extra) → DecoProgram.word qs z = [] := fun qs h => by
    rw [word_extends h hz, hzw]
  have Aw : ∀ qs : DecoProgram, (∃ extra, qs = ps ++ extra) → DecoProgram.word qs A = DecoProgram.word ps A :=
    fun qs h => word_extends h hA
  have e1 := eP1
  have e2 := extends_trans e1 eC1
  have e3 := extends_trans e2 eP2
  have e4 := extends_trans e3 eC2
  have e5 := extends_trans e4 eP3
  have e6 := extends_trans e5 eP4
  have e7 := extends_trans e6 eC3
  -- the three words
  have w1 : DecoProgram.word C1.1 C1.2 = (DecoProgram.word ps A).take k := by
    rw [hC1, DecoProgram.word_pushCopy _ _ _ (zw _ e1), hP1, (DecoProgram.piece_spec ps A k true).2]
    simp
  have w2 : DecoProgram.word C2.1 C2.2 = (DecoProgram.word ps A).drop (k + 1) := by
    rw [hC2, DecoProgram.word_pushCopy _ _ _ (zw _ e3), hP2, (DecoProgram.piece_spec _ A (k + 1) false).2]
    simp [Aw _ e2]
  have w3 : DecoProgram.word C3.1 C3.2 = ((DecoProgram.word ps A).take (k + 1)).drop k := by
    rw [hC3, DecoProgram.word_pushCopy _ _ _ (zw _ e6), hP4, (DecoProgram.piece_spec _ _ k false).2, hP3,
      (DecoProgram.piece_spec _ A (k + 1) true).2]
    simp [Aw _ e4]
  refine ⟨e7,show C1.2 < C3.1.length by omega,lC3,show C2.2 < C3.1.length by omega,?_,w3,?_⟩
  · show DecoProgram.word C3.1 C1.2 = _
    rw [word_extends (extends_trans (extends_trans (extends_trans (extends_trans eP2 eC2) eP3) eP4) eC3) lC1, w1]
  · show DecoProgram.word C3.1 C2.2 = _
    rw [word_extends (extends_trans (extends_trans eP3 eP4) eC3) lC2, w2]

/-- **The cuts at all strand starts** (ribbon and letter position), in order, with the addresses of
the three pieces of every start. -/
def cutStarts (z : ℕ) (addr : ℕ → ℕ) : DecoProgram → List StrandStart → DecoProgram × List (ℕ × ℕ × ℕ)
  | ps, [] => (ps,[])
  | ps, s :: rest =>
    let c := cutStart z ps (addr s.1) s.2
    let r := cutStarts z addr c.1 rest
    (r.1,c.2 :: r.2)

/-- The three pieces of a start in a program extending `ps`. -/
def CutPieces (ps qs : DecoProgram) (addr : ℕ → ℕ) (s : StrandStart) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < qs.length ∧ t.2.1 < qs.length ∧ t.2.2 < qs.length ∧
    DecoProgram.word qs t.1 = (DecoProgram.word ps (addr s.1)).take s.2 ∧
    DecoProgram.word qs t.2.1 = ((DecoProgram.word ps (addr s.1)).take (s.2 + 1)).drop s.2 ∧
    DecoProgram.word qs t.2.2 = (DecoProgram.word ps (addr s.1)).drop (s.2 + 1)

/-- Cut pieces stay valid in an extension. -/
theorem CutPieces.extend {ps qs rs : DecoProgram} {addr : ℕ → ℕ} {s : StrandStart} {t : ℕ × ℕ × ℕ}
    (h : CutPieces ps qs addr s t) (e : ∃ extra, rs = qs ++ extra) : CutPieces ps rs addr s t := by
  obtain ⟨l1,l2,l3,w1,w2,w3⟩ := h
  have l := length_extends e
  exact ⟨by omega,by omega,by omega,by rw [word_extends e l1, w1],by rw [word_extends e l2, w2],
    by rw [word_extends e l3, w3]⟩

/-- Cut pieces remain valid relative to a shorter base containing the address. -/
theorem CutPieces.base {ps qs rs : DecoProgram} {addr : ℕ → ℕ} {s : StrandStart} {t : ℕ × ℕ × ℕ}
    (h : CutPieces qs rs addr s t) (e : ∃ extra, qs = ps ++ extra) (hA : addr s.1 < ps.length) :
    CutPieces ps rs addr s t := by
  obtain ⟨l1,l2,l3,w1,w2,w3⟩ := h
  have := word_extends e hA
  exact ⟨l1,l2,l3,by rw [w1, this],by rw [w2, this],by rw [w3, this]⟩

/-- A pointwise relation implies a weaker one holding on the members. -/
theorem forall₂_imp_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → R' a b) → List.Forall₂ R' l₁ l₂
  | _, _, List.Forall₂.nil, _ => List.Forall₂.nil
  | a :: _, _, List.Forall₂.cons h t, H =>
    List.Forall₂.cons (H a List.mem_cons_self _ h) (forall₂_imp_mem t fun a' ha' => H a' (List.mem_cons_of_mem _ ha'))

/-- **The cuts at the strand starts extend the program, and give the three pieces of every start.** -/
theorem cutStarts_spec (z : ℕ) (addr : ℕ → ℕ) :
    ∀ (starts : List StrandStart) (ps : DecoProgram), z < ps.length → DecoProgram.word ps z = [] →
      (∀ s ∈ starts, addr s.1 < ps.length) →
      (∃ extra, (cutStarts z addr ps starts).1 = ps ++ extra) ∧
        List.Forall₂ (CutPieces ps (cutStarts z addr ps starts).1 addr) starts (cutStarts z addr ps starts).2
  | [], ps, _, _, _ => ⟨⟨[],by simp [cutStarts]⟩,List.Forall₂.nil⟩
  | s :: rest, ps, hz, hzw, hA => by
    obtain ⟨e,l1,l2,l3,w1,w2,w3⟩ := cutStart_spec z ps (addr s.1) s.2 hz hzw (hA s List.mem_cons_self)
    set c := cutStart z ps (addr s.1) s.2
    have lc := length_extends e
    have hz' : z < c.1.length := by omega
    have hzw' : DecoProgram.word c.1 z = [] := by rw [word_extends e hz, hzw]
    have hA' : ∀ s' ∈ rest, addr s'.1 < c.1.length := fun s' hs' => by
      have := hA s' (List.mem_cons_of_mem _ hs'); omega
    obtain ⟨e',f⟩ := cutStarts_spec z addr rest c.1 hz' hzw' hA'
    refine ⟨extends_trans e e',?_⟩
    simp only [cutStarts]
    refine List.Forall₂.cons ?_ (forall₂_imp_mem f fun s' hs' t h => h.base e (hA s' (List.mem_cons_of_mem _ hs')))
    exact CutPieces.extend ⟨l1,l2,l3,w1,w2,w3⟩ e'

end SymPlGH.Record.Direct
