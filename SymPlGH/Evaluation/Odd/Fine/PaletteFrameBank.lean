module

public import SymPlGH.Evaluation.Odd.Fine.ScaledBank
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Even.Direct.Even.EvenRouteFrameUnit

/-!
# The bank of frame matrices of a palette Lemma 15.16, Lemmas 13.19, 13.25 and 17.24

Section 15 (the actual maps of the palette at the physical boundary of the
words), Lemma 13.19 (crossings extend to words by cabling), Lemma 13.25 (the tensor rule).

The frame on `sort` is placed on the concatenated code words at the ordered product of the code
charts (`frameCableChart`), the letters on their own words and charts, and a word in the letters on
the concatenation of the words of its letters (`PaletteFrameData.palShores`, `palChart`). A frame
matrix on `Tup ⊗ Y_u` is a member when a nonzero multiple of it is a member of the code-map bank
between the frame placed beside the words (`PaletteFrameData.mem`).

The passage of a code through a word is a scaled member (`slot_word_pass`): through the empty word it
is the literal exchange, through a product the successive passage. Cabling over the slots gives the
passage of the frame through a word (`framePass`), and so the left tensor rule. With isometric charts
whose identities are members, the identity of the empty word, adjoints in the bank, the passages of
the codes through the letters as scaled members, and finitely many rays at the charts of the frame
beside the words, these form a `FrameBank` (`PaletteFrameData.frameBank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Opened SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

section Empty

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
  (e : Fin 0 → Bool) (pe : Fin 0 → Pal.PortCurrent)

/-- The empty chart is an isometry. -/
theorem emptyChart_iso : (emptyChart q)ᴴ * emptyChart q = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, emptyChart]

/-- A chart reindexed along `0 + a = a` is the ordered product with the empty chart on the left. -/
theorem chart_emptyLeft (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    A.submatrix (fun pins => pins ∘ Fin.cast (Nat.zero_add a).symm) (Equiv.punitProd I) =
      orderedProductChart (emptyChart q) A := by
  ext pins ⟨⟨⟩, i⟩
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, emptyChart, one_mul,
    Equiv.punitProd_apply, id]
  congr 1
  funext j
  simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
  congr 1
  ext
  simp

/-- A chart reindexed along `a + 0 = a` is the ordered product with the empty chart on the right. -/
theorem chart_emptyRight (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    A.submatrix (fun pins => pins ∘ Fin.cast (Nat.add_zero a).symm) (Equiv.prodPUnit I) =
      orderedProductChart A (emptyChart q) := by
  ext pins ⟨i, ⟨⟩⟩
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, emptyChart, mul_one,
    Equiv.prodPUnit_apply, id]
  rfl

/-- Appending an empty tuple on the left is a cast. -/
theorem append_emptyLeft {T : Type} (e : Fin 0 → T) (x : Fin a → T) :
    x ∘ Fin.cast (Nat.zero_add a) = Fin.append e x := by
  rw [Fin.append_left_nil e x rfl]

/-- Appending an empty tuple on the right is a cast. -/
theorem append_emptyRight {T : Type} (e : Fin 0 → T) (x : Fin a → T) :
    x ∘ Fin.cast (Nat.add_zero a) = Fin.append x e := by
  rw [Fin.append_right_nil x e rfl]

/-- Bank membership survives adding an empty input on the left. -/
theorem bank_emptyInputLeft {M : Matrix J I ℂ} (h : M ∈ Pal.currentCodeMapBank u v p p' A B) :
    M.submatrix id (Equiv.punitProd I) ∈ Pal.currentCodeMapBank (Fin.append e u) v (Fin.append pe p) p'
      (orderedProductChart (emptyChart q) A) B :=
  Pal.currentCodeMapBank_recastCuts h (Nat.zero_add a) rfl (append_emptyLeft e u) rfl
    (append_emptyLeft pe p) rfl (Equiv.punitProd I) (Equiv.refl J) (chart_emptyLeft A) rfl

/-- Bank membership survives adding an empty input on the right. -/
theorem bank_emptyInputRight {M : Matrix J I ℂ} (h : M ∈ Pal.currentCodeMapBank u v p p' A B) :
    M.submatrix id (Equiv.prodPUnit I) ∈ Pal.currentCodeMapBank (Fin.append u e) v (Fin.append p pe) p'
      (orderedProductChart A (emptyChart q)) B :=
  Pal.currentCodeMapBank_recastCuts h (Nat.add_zero a) rfl (append_emptyRight e u) rfl
    (append_emptyRight pe p) rfl (Equiv.prodPUnit I) (Equiv.refl J) (chart_emptyRight A) rfl

/-- Bank membership survives adding an empty output on the left. -/
theorem bank_emptyOutputLeft {M : Matrix J I ℂ} (h : M ∈ Pal.currentCodeMapBank u v p p' A B) :
    M.submatrix (Equiv.punitProd J) id ∈ Pal.currentCodeMapBank u (Fin.append e v) p (Fin.append pe p')
      A (orderedProductChart (emptyChart q) B) :=
  Pal.currentCodeMapBank_recastCuts h rfl (Nat.zero_add b) rfl (append_emptyLeft e v) rfl
    (append_emptyLeft pe p') (Equiv.refl I) (Equiv.punitProd J) rfl (chart_emptyLeft B)

/-- **The literal exchange of a code with the empty word is a member** when the identity of the
code is. -/
theorem bank_unitPass [DecidableEq I] (h : (1 : Matrix I I ℂ) ∈ Pal.currentCodeMapBank u u p p A A) :
    coordinateCodeExchange (D := I) (X := Unit) ∈ Pal.currentCodeMapBank (Fin.append u e) (Fin.append e u)
      (Fin.append p pe) (Fin.append pe p) (orderedProductChart A (emptyChart q))
      (orderedProductChart (emptyChart q) A) := by
  have k := bank_emptyOutputLeft e pe (bank_emptyInputRight e pe h)
  convert k using 1
  ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  simp [coordinateCodeExchange, Matrix.one_apply]

end Empty

section Cable

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}

/-- Scaling each passage by `e i` scales the cable blocks by the product of the `e i`. -/
theorem cableBlocks_smul {X : Type} [Fintype X] [DecidableEq X] :
    ∀ {k : ℕ} {C : Fin k → Type} (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) (e : Fin k → ℂ)
      (a c : ∀ i, C i), cableBlocks (fun i => e i • P i) a c = (∏ i, e i) • cableBlocks P a c
  | 0, C, P, e, a, c => by simp [cableBlocks]
  | k + 1, C, P, e, a, c => by
    have tail := cableBlocks_smul (fun i => P i.succ) (fun i => e i.succ) (fun i => a i.succ)
      (fun i => c i.succ)
    rw [cableBlocks_succ, cableBlocks_succ P, Fin.prod_univ_succ]
    have hb : passageBlock (e 0 • P 0) (a 0) (c 0) = e 0 • passageBlock (P 0) (a 0) (c 0) := rfl
    change passageBlock (e 0 • P 0) (a 0) (c 0) *
      cableBlocks (fun i => e i.succ • P i.succ) (fun i => a i.succ) (fun i => c i.succ) = _
    rw [hb, tail, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Scaling each passage by `e i` scales the cable passage by the product of the `e i`. -/
theorem cablePass_smul {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {C : Fin k → Type}
    (P : ∀ i, Matrix (X × C i) (C i × X) ℂ) (e : Fin k → ℂ) :
    cablePass (fun i => e i • P i) = (∏ i, e i) • cablePass P := by
  ext ⟨y, a⟩ ⟨c, z⟩
  change cableBlocks (fun i => e i • P i) a c y z = (∏ i, e i) * cableBlocks P a c y z
  rw [cableBlocks_smul]
  rfl

/-- **The cabled passage of scaled slot passages is a scaled member.** -/
theorem scaledMem_frameCable {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {x : Fin m → Bool} {w : Fin m → Pal.PortCurrent} {H : Matrix (Fin m → Fin q ⊕ Fin q) X ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix X X ℂ) ∈ Pal.currentCodeMapBank x x w w H H)
    {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter Pal)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ)
    (iso : ∀ i, (χ i)ᴴ * χ i = 1)
    (wire : ∀ i, (1 : Matrix (C i) (C i) ℂ) ∈ Pal.currentCodeMapBank (shores (W i)) (shores (W i))
      (currents (W i)) (currents (W i)) (χ i) (χ i))
    (pass : ∀ i, Matrix (X × C i) (C i × X) ℂ)
    (mem : ∀ i, pass i ∈ Pal.ScaledMem (Fin.append (shores (W i)) x) (Fin.append x (shores (W i)))
      (Fin.append (currents (W i)) w) (Fin.append w (currents (W i)))
      (orderedProductChart (χ i) H) (orderedProductChart H (χ i))) :
    cablePass pass ∈ Pal.ScaledMem (Fin.append (shores (frameCableWord W)) x)
      (Fin.append x (shores (frameCableWord W))) (Fin.append (currents (frameCableWord W)) w)
      (Fin.append w (currents (frameCableWord W)))
      (orderedProductChart (frameCableChart W χ) H) (orderedProductChart H (frameCableChart W χ)) := by
  choose e he hm using mem
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.mpr fun i _ => he i, ?_⟩
  rw [← cablePass_smul]
  exact currentCodeMapBank_frameCable hIso wireH W χ iso wire (fun i => e i • pass i) hm

end Cable

section Data

variable {q : ℕ} {Pr : Presentation q q} (Pal : ResiduePalette Pr)
  {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {L : Type} (Y : L → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]

/-- **The codes and the letters on the palette**: words and isometric charts whose identities are
members, and the identity of the empty word as a member. -/
structure PaletteFrameData where
  codeWord : σ → Word (Letter Pal)
  codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (F.X s) ℂ
  codeIso : ∀ s, (codeChart s)ᴴ * codeChart s = 1
  codeWire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ Pal.currentCodeMapBank (shores (codeWord s))
    (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s)
  letterWord : L → Word (Letter Pal)
  letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin q ⊕ Fin q) (Y a) ℂ
  letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1
  letterWire : ∀ a, (1 : Matrix (Y a) (Y a) ℂ) ∈ Pal.currentCodeMapBank (shores (letterWord a))
    (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a)) (letterChart a)
    (letterChart a)
  emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal)))
    (shores (.empty : Word (Letter Pal))) (currents (.empty : Word (Letter Pal)))
    (currents (.empty : Word (Letter Pal))) (emptyChart q) (emptyChart q)

namespace PaletteFrameData

variable {Pal F Y} (D : PaletteFrameData Pal F Y)

/-- The number of pins of a word in the letters. -/
def palLen : Word L → ℕ
  | .empty => 0
  | .letter a => len (D.letterWord a)
  | .tensor u v => palLen u + palLen v

/-- The shores of a word in the letters. -/
def palShores : ∀ u : Word L, Fin (D.palLen u) → Bool
  | .empty => shores (.empty : Word (Letter Pal))
  | .letter a => shores (D.letterWord a)
  | .tensor u v => Fin.append (palShores u) (palShores v)

/-- The currents of a word in the letters. -/
def palCurrents : ∀ u : Word L, Fin (D.palLen u) → Pal.PortCurrent
  | .empty => currents (.empty : Word (Letter Pal))
  | .letter a => currents (D.letterWord a)
  | .tensor u v => Fin.append (palCurrents u) (palCurrents v)

/-- The chart of a word in the letters. -/
def palChart : ∀ u : Word L, Matrix (Fin (D.palLen u) → Fin q ⊕ Fin q) (wordTy Y u) ℂ
  | .empty => emptyChart q
  | .letter a => D.letterChart a
  | .tensor u v => orderedProductChart (palChart u) (palChart v)

/-- The palette chart of every word is an isometry. -/
theorem pal_iso : ∀ u : Word L, (D.palChart u)ᴴ * D.palChart u = 1
  | .empty => emptyChart_iso
  | .letter a => D.letterIso a
  | .tensor u v => orderedProductChart_isometry _ _ (pal_iso u) (pal_iso v)

/-- The identity on every palette word lies in the bank. -/
theorem pal_wire : ∀ u : Word L, (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) ∈
    Pal.currentCodeMapBank (D.palShores u) (D.palShores u) (D.palCurrents u) (D.palCurrents u)
      (D.palChart u) (D.palChart u)
  | .empty => D.emptyWire
  | .letter a => D.letterWire a
  | .tensor u v => by
    have h := Pal.currentCodeMapBank_parallel (pal_wire u) (pal_wire v)
    rwa [Matrix.one_kronecker_one] at h

variable {n : ℕ} (sort : Fin (n + 2) → σ)

/-- The shores of the frame. -/
abbrev frameShores := shores (frameCableWord fun i => D.codeWord (sort i))

/-- The currents of the frame. -/
abbrev frameCurrents := currents (frameCableWord fun i => D.codeWord (sort i))

/-- The chart of the frame. -/
abbrev frameChart : Matrix (Fin (len (frameCableWord fun i => D.codeWord (sort i))) → Fin q ⊕ Fin q)
    (F.Tup sort) ℂ :=
  frameCableChart (fun i => D.codeWord (sort i)) (fun i => D.codeChart (sort i))

/-- The frame chart is an isometry. -/
theorem frame_iso : (D.frameChart sort)ᴴ * D.frameChart sort = 1 :=
  frameCableChart_isometry _ _ fun i => D.codeIso (sort i)

/-- The identity on the frame lies in the bank. -/
theorem frame_wire : (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ∈ Pal.currentCodeMapBank (D.frameShores sort)
    (D.frameShores sort) (D.frameCurrents sort) (D.frameCurrents sort) (D.frameChart sort)
    (D.frameChart sort) :=
  frameCableChart_wire _ _ fun i => D.codeWire (sort i)

/-- The shores of the frame beside a word. -/
abbrev fullShores (u : Word L) := Fin.append (D.frameShores sort) (D.palShores u)

/-- The currents of the frame beside a word. -/
abbrev fullCurrents (u : Word L) := Fin.append (D.frameCurrents sort) (D.palCurrents u)

/-- The chart of the frame beside a word. -/
abbrev fullChart (u : Word L) := orderedProductChart (D.frameChart sort) (D.palChart u)

/-- The full chart of every word is an isometry. -/
theorem full_iso (u : Word L) : (D.fullChart sort u)ᴴ * D.fullChart sort u = 1 :=
  orderedProductChart_isometry _ _ (D.frame_iso sort) (D.pal_iso u)

/-- **The frame matrices realized on the palette**, up to a nonzero scalar. -/
def mem (u v : Word L) : Set (Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ) :=
  Pal.ScaledMem (D.fullShores sort u) (D.fullShores sort v) (D.fullCurrents sort u)
    (D.fullCurrents sort v) (D.fullChart sort u) (D.fullChart sort v)

variable (P : ∀ a, F.Carrier (Y a))

/-- The passages of the codes through the letters are scaled members. -/
def SlotPasses : Prop :=
  ∀ a s, (P a).pass s ∈ Pal.ScaledMem (Fin.append (shores (D.codeWord s)) (shores (D.letterWord a)))
    (Fin.append (shores (D.letterWord a)) (shores (D.codeWord s)))
    (Fin.append (currents (D.codeWord s)) (currents (D.letterWord a)))
    (Fin.append (currents (D.letterWord a)) (currents (D.codeWord s)))
    (orderedProductChart (D.codeChart s) (D.letterChart a))
    (orderedProductChart (D.letterChart a) (D.codeChart s))

variable {P}

/-- **The passage of a code through a word is a scaled member.** -/
theorem slot_word_pass (hP : D.SlotPasses P) : ∀ (w : Word L) (s : σ),
    (wordCar P w).pass s ∈ Pal.ScaledMem (Fin.append (shores (D.codeWord s)) (D.palShores w))
      (Fin.append (D.palShores w) (shores (D.codeWord s)))
      (Fin.append (currents (D.codeWord s)) (D.palCurrents w))
      (Fin.append (D.palCurrents w) (currents (D.codeWord s)))
      (orderedProductChart (D.codeChart s) (D.palChart w))
      (orderedProductChart (D.palChart w) (D.codeChart s))
  | .empty, s => ResiduePalette.scaledMem_of_mem (bank_unitPass _ _ (D.codeWire s))
  | .letter a, s => hP a s
  | .tensor u v, s => ResiduePalette.scaledMem_successiveCarrierPassage (D.codeIso s) (D.pal_iso u)
      (D.pal_iso v) (slot_word_pass hP u s) (slot_word_pass hP v s) (D.pal_wire u) (D.pal_wire v)

/-- **The passage of the frame through a word is a scaled member.** -/
theorem framePass (hP : D.SlotPasses P) (w : Word L) :
    F.framePassage (wordCar P w) sort ∈ Pal.ScaledMem (Fin.append (D.frameShores sort) (D.palShores w))
      (Fin.append (D.palShores w) (D.frameShores sort))
      (Fin.append (D.frameCurrents sort) (D.palCurrents w))
      (Fin.append (D.palCurrents w) (D.frameCurrents sort))
      (orderedProductChart (D.frameChart sort) (D.palChart w))
      (orderedProductChart (D.palChart w) (D.frameChart sort)) :=
  scaledMem_frameCable (D.pal_iso w) (D.pal_wire w) (fun i => D.codeWord (sort i))
    (fun i => D.codeChart (sort i)) (fun i => D.codeIso (sort i)) (fun i => D.codeWire (sort i))
    (fun i => (wordCar P w).pass (sort i)) (fun i => D.slot_word_pass hP w (sort i))

/-- Identities are frame bank members. -/
theorem id_mem (u : Word L) :
    (1 : Matrix (F.Tup sort × wordTy Y u) (F.Tup sort × wordTy Y u) ℂ) ∈ D.mem sort u u := by
  have h := Pal.currentCodeMapBank_parallel (D.frame_wire sort) (D.pal_wire u)
  rw [Matrix.one_kronecker_one] at h
  exact ResiduePalette.scaledMem_of_mem h

/-- Frame bank members compose. -/
theorem comp_mem {u v w : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    {N : Matrix (F.Tup sort × wordTy Y w) (F.Tup sort × wordTy Y v) ℂ} (hM : M ∈ D.mem sort u v)
    (hN : N ∈ D.mem sort v w) : N * M ∈ D.mem sort u w :=
  ResiduePalette.scaledMem_series (D.full_iso sort v) hM hN

/-- For an adjoint-closed palette, adjoints of frame bank members are members. -/
theorem adjoint_mem (adj : Pal.AdjointClosed) {u v : Word L}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.mem sort u v) :
    Mᴴ ∈ D.mem sort v u :=
  ResiduePalette.scaledMem_adjoint' adj hM

/-- Right tensors of frame bank members are members. -/
theorem rtensor_mem {u v : Word L} (w : Word L)
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.mem sort u v) :
    rtensorMat M (wordTy Y w) ∈ D.mem sort (.tensor u w) (.tensor v w) := by
  let f : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ →
      Matrix (F.Tup sort × (wordTy Y v × wordTy Y w)) (F.Tup sort × (wordTy Y u × wordTy Y w)) ℂ :=
    fun T => ((T ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ)).submatrix id
      (Equiv.prodAssoc (F.Tup sort) (wordTy Y u) (wordTy Y w)).symm).submatrix
      (Equiv.prodAssoc (F.Tup sort) (wordTy Y v) (wordTy Y w)).symm id
  have key : rtensorMat M (wordTy Y w) = f M := by
    ext ⟨i, y', z'⟩ ⟨j, y, z⟩
    simp [f, rtensorMat, Matrix.kroneckerMap_apply]
  rw [key]
  refine ResiduePalette.scaledMem_map f (fun e T => ?_) (fun T hT => ?_) hM
  · ext i j
    simp [f, Matrix.kroneckerMap_apply, mul_assoc]
  · exact Pal.currentCodeMapBank_assocOutputRight (Pal.currentCodeMapBank_assocInputRight
      (Pal.currentCodeMapBank_parallel hT (D.pal_wire w)))

/-- The frame passage of a slot-passing carrier lies in the scaled bank. -/
theorem passIn_mem (hP : D.SlotPasses P) (w u : Word L) :
    passInMat (F.framePassage (wordCar P w) sort) (wordTy Y u) ∈
      Pal.ScaledMem (D.fullShores sort (.tensor w u)) (Fin.append (D.palShores w) (D.fullShores sort u))
        (D.fullCurrents sort (.tensor w u)) (Fin.append (D.palCurrents w) (D.fullCurrents sort u))
        (D.fullChart sort (.tensor w u)) (orderedProductChart (D.palChart w) (D.fullChart sort u)) := by
  let f : Matrix (wordTy Y w × F.Tup sort) (F.Tup sort × wordTy Y w) ℂ →
      Matrix (wordTy Y w × (F.Tup sort × wordTy Y u)) (F.Tup sort × (wordTy Y w × wordTy Y u)) ℂ :=
    fun T => ((T ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)).submatrix id
      (Equiv.prodAssoc (F.Tup sort) (wordTy Y w) (wordTy Y u)).symm).submatrix
      (Equiv.prodAssoc (wordTy Y w) (F.Tup sort) (wordTy Y u)).symm id
  have key : passInMat (F.framePassage (wordCar P w) sort) (wordTy Y u) =
      f (F.framePassage (wordCar P w) sort) := by
    ext ⟨z, t, y⟩ ⟨t', z', y'⟩
    simp [f, passInMat, Matrix.kroneckerMap_apply]
  rw [key]
  refine ResiduePalette.scaledMem_map f (fun e T => ?_) (fun T hT => ?_) (D.framePass sort hP w)
  · ext i j
    simp [f, Matrix.kroneckerMap_apply, mul_assoc]
  · exact Pal.currentCodeMapBank_assocOutputRight (Pal.currentCodeMapBank_assocInputRight
      (Pal.currentCodeMapBank_parallel hT (D.pal_wire u)))

/-- Left tensors of frame bank members through slot-passing carriers are members. -/
theorem ltensor_mem (adj : Pal.AdjointClosed) (hP : D.SlotPasses P) {u v : Word L} (w : Word L)
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ D.mem sort u v) :
    ltensorMat (F.framePassage (wordCar P w) sort) M ∈ D.mem sort (.tensor w u) (.tensor w v) := by
  have mid := ResiduePalette.scaledMem_parallel (ResiduePalette.scaledMem_of_mem (D.pal_wire w)) hM
  have first := ResiduePalette.scaledMem_series
    (orderedProductChart_isometry _ _ (D.pal_iso w) (D.full_iso sort u)) (D.passIn_mem sort hP w u) mid
  have last := ResiduePalette.scaledMem_adjoint' adj (D.passIn_mem sort hP w v)
  have h := ResiduePalette.scaledMem_series
    (orderedProductChart_isometry _ _ (D.pal_iso w) (D.full_iso sort v)) first last
  unfold ltensorMat
  rw [Matrix.mul_assoc]
  exact h

/-- The reassociation matrices are frame bank members. -/
theorem assoc_mem (u v w : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (F.Tup sort × wordTy Y (.tensor u (.tensor v w)))
        (F.Tup sort × wordTy Y (.tensor (.tensor u v) w)) ℂ) ∈
      D.mem sort (.tensor (.tensor u v) w) (.tensor u (.tensor v w)) := by
  have h1 := Pal.currentCodeMapBank_assocOutputRight (D.pal_wire (.tensor (.tensor u v) w))
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have key : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :
      Matrix (F.Tup sort × wordTy Y (.tensor u (.tensor v w)))
        (F.Tup sort × wordTy Y (.tensor (.tensor u v) w)) ℂ) =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (1 : Matrix ((wordTy Y u × wordTy Y v) × wordTy Y w) ((wordTy Y u × wordTy Y v) × wordTy Y w) ℂ).submatrix
          (Equiv.prodAssoc (wordTy Y u) (wordTy Y v) (wordTy Y w)).symm id := by
    ext ⟨t, x, y, z⟩ ⟨t', ⟨x', y'⟩, z'⟩
    change (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) t t' *
        star (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w) ((x', y'), z') (x, (y, z))) =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) t t' *
        (1 : Matrix ((wordTy Y u × wordTy Y v) × wordTy Y w) ((wordTy Y u × wordTy Y v) × wordTy Y w) ℂ)
          ((x, y), z) ((x', y'), z')
    simp only [CodeFamily.Carrier.assocMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [key]
  exact ResiduePalette.scaledMem_of_mem h2

/-- The left unitor matrices are frame bank members. -/
theorem leftUnitor_mem (u : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) ∈ D.mem sort (.tensor .empty u) u := by
  have h1 := bank_emptyInputLeft (shores (.empty : Word (Letter Pal)))
    (currents (.empty : Word (Letter Pal))) (D.pal_wire u)
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have e : (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ) =
      (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ).submatrix id (Equiv.punitProd (wordTy Y u)) := by
    ext y ⟨⟨⟩, y'⟩
    simp [CodeFamily.Carrier.leftUnitorMat, Matrix.one_apply, eq_comm]
  rw [e]
  exact ResiduePalette.scaledMem_of_mem h2

/-- The right unitor matrices are frame bank members. -/
theorem rightUnitor_mem (u : Word L) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) ∈ D.mem sort (.tensor u .empty) u := by
  have h1 := bank_emptyInputRight (shores (.empty : Word (Letter Pal)))
    (currents (.empty : Word (Letter Pal))) (D.pal_wire u)
  have h2 := Pal.currentCodeMapBank_parallel (D.frame_wire sort) h1
  have e : (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
      Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ) =
      (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ).submatrix id (Equiv.prodPUnit (wordTy Y u)) := by
    ext y ⟨y', ⟨⟩⟩
    simp [CodeFamily.Carrier.rightUnitorMat, Matrix.one_apply, eq_comm]
  rw [e]
  exact ResiduePalette.scaledMem_of_mem h2

/-- Finitely many rays of the code-map bank between the frame placed beside two words. -/
def RaysFinite : Prop :=
  ∀ u v : Word L, (projectiveRay ℂ '' (Pal.currentCodeMapBank (D.fullShores sort u) (D.fullShores sort v)
    (D.fullCurrents sort u) (D.fullCurrents sort v) (D.fullChart sort u) (D.fullChart sort v) :
      Set (Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ))).Finite

/-- **The bank of frame matrices of the palette** Lemma 15.16, Lemma 17.24: the frame matrices on
`Tup ⊗ Y_u` realized on the palette up to a nonzero scalar, when the bank is closed under adjoints,
the passages of the codes through the letters are scaled members, and the bank has finitely many rays
at the charts of the frame beside the words. -/
def frameBank (adj : Pal.AdjointClosed) (hP : D.SlotPasses P) (fin : D.RaysFinite sort) :
    FrameBank (sort := sort) (Y := Y) P where
  mem := D.mem sort
  id_mem := D.id_mem sort
  comp_mem := D.comp_mem sort
  adjoint_mem := D.adjoint_mem sort adj
  rtensor_mem := D.rtensor_mem sort
  ltensor_mem := D.ltensor_mem sort adj hP
  assoc_mem := D.assoc_mem sort
  leftUnitor_mem := D.leftUnitor_mem sort
  rightUnitor_mem := D.rightUnitor_mem sort
  finite u v := (fin u v).subset ResiduePalette.rays_scaledMem_subset

end PaletteFrameData

end Data

end SymPlGH.Evaluation.Odd.Fine
