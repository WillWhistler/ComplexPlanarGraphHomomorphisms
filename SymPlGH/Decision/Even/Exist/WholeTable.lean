module

public import SymPlGH.Decision.Even.Exist.WholeLetters
public import SymPlGH.Decision.Even.Exist.Table
public import SymPlGH.Decision.Even.Exist.ReaderDecoders
public import SymPlGH.Even.Direct.Table.TableStrandLaws

/-!
# The laws of the table of an even certificate at whole letters

Theorem 42.1, test 2 (the whole letters, field packets and bank letters are based at
one by Section 14. All interior path changes occur inside these letters), at the actual data of
Theorem 42.2. Every listed letter of the certificate is a word of letters of the replay table chained from the
source one back to it, read as one letter (`WholeLetters`). The passages of the letters of the replay table, read in `ℂ`
(`tableBlocksC`), are magic with their mates, and every oriented letter has the cube of its source path
(`EvenTableLetters.magic`, `mate`, `cube`); so the whole letters are magic, and a word chained at one has the cube from
the crossing at the source one to itself. With the slots of the passages holding the whole blocks, the Hadamard slot
and the crossing at the source one satisfying their laws, no coupon and the squares of every decoder, the certificate
has the laws of the table (`roleLaws_of_whole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Complex

variable (E : EvenTableLetters D DL DR C)

/-- **The passages of the letters of the replay table read in `ℂ`.** -/
def tableBlocksC (sh : Bool) : Blocks ℂ := fun a j i u v => E.K.complexEmbedding (E.pass sh a j i u v)

/-- The source crossings read in `ℂ`. -/
def crossingC (u : ℕ) : ℕ → ℕ → ℕ → ℕ → ℂ := fun f c y x => E.K.complexEmbedding (unitCrossing D E.ι u f c y x)

/-- The table blocks on each shore are magic blocks. -/
theorem magicBlocks_C (sh : Bool) : MagicBlocks E.dim E.oldLetters q (tableBlocksC E sh) :=
  magicBlocks_map E.K.complexEmbedding E.star_emb (E.magic sh) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun x hx j i a b hin => by
      simp only [tableBlocksC]
      obtain ⟨n, o⟩ := x
      cases o
      · rw [E.pass_eq_zero_of_not_lt sh n hx j i a b hin, map_zero]
      · have e : E.pass sh (n, true) j i a b = E.pass sh (n, false) i j b a := E.mate sh (n, false) hx j i a b
        rw [e, E.pass_eq_zero_of_not_lt sh n hx i j b a (fun h => hin ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩), map_zero])

/-- The table blocks at the dual of an old letter are the transposed blocks. -/
theorem mate_C (sh : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) (j i a b : ℕ) :
    tableBlocksC E sh (x.1, !x.2) j i a b = tableBlocksC E sh x i j b a :=
  congrArg E.K.complexEmbedding (E.mate sh x hx j i a b)

/-- **Every oriented letter of the replay table has the cube of its source path, in `ℂ`.** -/
theorem letterCube_C (a : Letter) (ha : a.1 ∈ E.oldLetters) :
    LetterCube E.dim q (tableBlocksC E false) (tableBlocksC E true) a
      (crossingC E (letterPathOf E.letterPath a).1) (crossingC E (letterPathOf E.letterPath a).2) :=
  letterCube_map E.K.complexEmbedding (E.cube a ((E.mem_oldLetters a.1).1 ha))
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl)

/-- **A word of letters of the replay table chained from the source one back to it has the cube from the crossing at
the source one to itself** (Section 14). -/
theorem wordCube_C (W : Word) (hW : ∀ a ∈ W, a.1 ∈ E.oldLetters) (chain : PathChain E.letterPath 1 W) :
    WordCube E.dim q (tableBlocksC E false) (tableBlocksC E true) W (crossingC E 1) (crossingC E 1) :=
  wordCube_of_chain (σ := crossingC E) E.letterPath E.oldLetters (fun a ha => letterCube_C E a ha) W 1 hW chain

end Complex

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}

/-- **The certificate letters are whole letters of the replay table** (Theorem 42.2): the colours are those of the
table, every whole letter is a word of table letters, the listed ones chained from the source one back to it and of
the dimension of their words, and the passage slots of the listed letters hold the whole blocks of the passages of
both strands and both orientations. -/
structure WholeFill (E : EvenTableLetters D DL DR C) (wl : ℕ → Word) (s : Shape) (lay : EvenLayout) (R : EvenRoles)
    (A : ℕ → FM) : Prop where
  P : lay.P = q
  old : ∀ c, ∀ a ∈ wl c, a.1 ∈ E.oldLetters
  chain : ∀ x < R.letters.length, PathChain E.letterPath 1 (wl x)
  dim : ∀ x < R.letters.length, R.dim x = wholeDim E.dim wl x
  pass : ∀ sh o, ∀ x < R.letters.length, ∀ j i a b, j < q → i < q → a < R.dim x → b < R.dim x →
    (evenAug s lay).mat A (R.slot sh (x, o)) (a * q + j) (i * R.dim x + b) =
      wholeBlocks E.dim wl q (tableBlocksC E sh) (x, o) j i a b

/-- **The laws of the table of an even certificate at whole letters** (Theorem 42.1 at the actual data of
Lemma 14.20): the listed letters are words of letters of the replay table chained at the source one, with the
dimensions of the words; their passage slots hold the whole blocks of the passages of both strands and both
orientations; the source path of every letter is `(1, 1)`; the Hadamard slot and the crossing at the source
one satisfy their laws, and the crossing at the source one is the image of `s_1` at the colours; no coupon is
listed; and every decoder has its squares. -/
theorem roleLaws_of_whole (E : EvenTableLetters D DL DR C) (wl : ℕ → Word) (W : WholeFill E wl s lay R A)
    (hpath : ∀ x < R.letters.length, rolePath R x = (1, 1))
    (hH : (hadOf lay.P ((evenAug s lay).mat A R.hslot)).IsHadamard)
    (hcross₁ : ∀ f c y x, f < lay.P → c < lay.P → y < lay.P → x < lay.P →
      sigmaR s lay A R 1 f c y x = crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x)
    (hsig : ∀ f c y x, f < q → c < q → y < q → x < q → sigmaR s lay A R 1 f c y x = crossingC E 1 f c y x)
    (hcpn : R.coupons = []) (hdec : ∀ D' ∈ R.decoders, DecoderSquares s lay A R D') :
    RoleLaws s lay A R := by
  have hP := W.P
  have hold : ∀ x < R.letters.length, ∀ a ∈ wl x, a.1 ∈ E.oldLetters := fun x _ => W.old x
  have hchain := W.chain
  have hdim := W.dim
  have hpass := W.pass
  have hmem : ∀ x : ℕ, x ∈ List.range R.letters.length → x < R.letters.length := fun x hx => List.mem_range.1 hx
  -- the passages agree with the whole blocks in range and vanish out of range
  have agree : ∀ sh, ∀ x : Letter, x.1 ∈ List.range R.letters.length → ∀ j i a b, j < lay.P → i < lay.P →
      a < R.dim x.1 → b < R.dim x.1 → passR s lay A R sh x j i a b =
        RingHom.id ℂ (wholeBlocks E.dim wl q (tableBlocksC E sh) x j i a b) := by
    intro sh x hx j i a b hj hi ha hb
    simp only [passR, hbOf, passBlock, RingHom.id_apply]
    rw [ite_eq_left ⟨hj, hi, ha, hb⟩, hP]
    rw [hP] at hj hi
    exact hpass sh x.2 x.1 (hmem _ hx) j i a b hj hi ha hb
  have out : ∀ sh, ∀ x : Letter, x.1 ∈ List.range R.letters.length → ∀ j i a b,
      ¬ (j < lay.P ∧ i < lay.P ∧ a < R.dim x.1 ∧ b < R.dim x.1) → passR s lay A R sh x j i a b = 0 := by
    intro sh x _ j i a b hin
    simp only [passR, hbOf, passBlock]
    exact ite_eq_right hin
  have hW : ∀ c ∈ List.range R.letters.length, MagicBlocks.OnWord E.oldLetters (wl c) :=
    fun c hc a ha => hold c (hmem c hc) a ha
  have mateE : ∀ c, c < R.letters.length → ∀ x ∈ wl c, ∀ j i u v,
      tableBlocksC E false (x.1, !x.2) j i u v = tableBlocksC E false x i j v u :=
    fun c hc x hx => mate_C E false x (hold c hc x hx)
  refine
    { magic := fun sh => ?_
      mate := fun sh x hx j i a b => ?_
      hadamard := hH
      cross := hcross₁
      cube := fun x hx => ?_
      natural := fun c hc => by rw [hcpn] at hc; exact absurd hc List.not_mem_nil
      own := (decoderLaws_of_squares hdec).1
      oppR := (decoderLaws_of_squares hdec).2.1
      oppL := (decoderLaws_of_squares hdec).2.2 }
  · have hw := magicBlocks_whole (wl := wl) (magicBlocks_C E sh) (List.range R.letters.length) hW
    have hw' : MagicBlocks R.dim (List.range R.letters.length) lay.P (wholeBlocks E.dim wl q (tableBlocksC E sh)) := by
      rw [hP]
      exact magicBlocks_mono hw (fun x hx => hx) fun x hx => (hdim x (hmem x hx)).symm
    exact magicBlocks_map (RingHom.id ℂ) (fun _ => rfl) hw' (agree sh) (out sh)
  · have hx' : x.1 ∈ List.range R.letters.length := List.mem_range.2 hx
    by_cases hin : j < lay.P ∧ i < lay.P ∧ a < R.dim x.1 ∧ b < R.dim x.1
    · obtain ⟨hj, hi, ha, hb⟩ := hin
      rw [agree sh (x.1, !x.2) hx' j i a b hj hi ha hb, agree sh x hx' i j b a hi hj hb ha]
      obtain ⟨c, o⟩ := x
      cases o <;> simp [wholeBlocks]
    · rw [out sh (x.1, !x.2) hx' j i a b hin, out sh x hx' i j b a fun h => hin ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩]
  · have hx' : x ∈ List.range R.letters.length := List.mem_range.2 hx
    have wc := wordCube_C E (wl x) (hold x hx) (hchain x hx)
    have lc := letterCube_whole (x := x) wc
    have lc' : LetterCube R.dim lay.P (wholeBlocks E.dim wl q (tableBlocksC E false))
        (wholeBlocks E.dim wl q (tableBlocksC E true)) (x, false) (crossingC E 1) (crossingC E 1) := by
      rw [hP]
      exact letterCube_congr lc (hdim x hx).symm
    have hp := hpath x hx
    simp only [rolePath, Prod.mk.injEq] at hp
    rw [hp.1, hp.2]
    refine letterCube_map (RingHom.id ℂ) lc' (fun j i c e hj hi hc he => agree false _ hx' j i c e hj hi hc he)
      (fun j i c e hj hi hc he => agree true _ hx' j i c e hj hi hc he) ?_ ?_
    · intro f c y z hf hc hy hz
      rw [hP] at hf hc hy hz
      exact hsig f c y z hf hc hy hz
    · intro f c y z hf hc hy hz
      rw [hP] at hf hc hy hz
      exact hsig f c y z hf hc hy hz

end SymPlGH.Decision.Even.Exist
