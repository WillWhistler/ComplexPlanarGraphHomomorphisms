module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripNest
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix
public import SymPlGH.Evaluation.Odd.Record.StripNestRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted

/-!
# Section 14 on the probe rows of a nested word subdivision at the lifts

Section 14 (`P ⊗ L` at the right block `b` has the multiplicities of `P` at the right block `c`, `L` being a total
line of rank one at each pair of its bijection, and `L' Q` relabels the left blocks of `Q` bijectively; so `T_c` is a
unitary image of the column `t_b` tensored with a nonzero map, and the update is linear on the whole column: no
nonzero row cancels. The proof is an induction over the letters), read in the labelled frame of
Section 14: the child of a word subdivision of an island core can be twisted.

The probe rows of a matrix keep the matrix units on the side where the matrix is linear: a right-linear matrix keeps the
right block and index and does not depend on the right index (`MultLines.basisRow_rightProj`,
`MultLines.basisRow_rightLin_indep`); a left-linear one keeps the left block and index and does not depend on the left
index (`MultLines.basisRow_leftLin_proj`, `MultLines.basisRow_leftLin_indep`). The probe row of the identity matrix of
a line is the indicator of its line (`MultLines.mrow_one_line`), and a tensor step with it only relabels
(`MultLines.tensP_oneRight_ne_zero_iff`, `MultLines.tensP_oneLeft_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The probe rows of linear matrices -/

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- Without a line of the selected word at the column the probe row of a matrix vanishes. -/
theorem mrow_eq_zero_of_leftOf {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (h : M.leftOf sv c = none) : ML.mrow V sv ev c = 0 := by
  funext p o q
  by_contra hne
  obtain ⟨-, hq, hb⟩ := ML.mrow_ne_zero V sv ev c p o q hne
  rw [hq, h] at hb
  exact absurd hb (by simp)

/-- **A right-linear matrix does not depend on the right index.** -/
theorem basisRow_rightLin_indep {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) V)
    (s : SelOver R u) (s' : SelOver R v) (b b' c : Fin M.blocks) (ι : M.MIdx s.1 b c) (ι' : M.MIdx s'.1 b' c)
    (j : Fin (M.size b)) (j' : Fin (M.size b')) (k k₀ : Fin (M.size c)) :
    ML.basisRow V ⟨s, b, c, ι, j, k₀⟩ ⟨s', b', c, ι', j', k₀⟩ =
      ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨s', b', c, ι', j', k⟩ := by
  unfold basisRow
  rw [← ML.basisVec_rightUnit' c k k₀ s b ι j, Matrix.mulVec_mulVec, hV (M.unit c k k₀), ← Matrix.mulVec_mulVec,
    ML.basisCoef_rightUnit']
  simp

/-- **A left-linear matrix keeps the left block and the left index**: its row vanishes unless the output index has the
left block and left index of the input. -/
theorem basisRow_leftLin_proj {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (hV : R.TwistedBy laws 1 V)
    (p : M.BasisIdx u) (r : M.BasisIdx v) (hne : ML.basisRow V p r ≠ 0) :
    ∃ h : p.2.1 = r.2.1, (h ▸ p.2.2.2.2.1) = r.2.2.2.2.1 := by
  obtain ⟨s, b, c, ι, j, k⟩ := p
  obtain ⟨s', b', c', ι', j', k'⟩ := r
  unfold basisRow at hne
  rw [← ML.basisVec_leftUnit b j j s c ι k, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ML.basisCoef_leftUnit] at hne
  by_cases hb : b = b'
  · subst hb
    by_cases hj : j = j'
    · exact ⟨rfl, hj⟩
    · simp [hj] at hne
  · simp [hb] at hne

/-- **A left-linear matrix does not depend on the left index.** -/
theorem basisRow_leftLin_indep {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (hV : R.TwistedBy laws 1 V)
    (s : SelOver R u) (s' : SelOver R v) (b c c' : Fin M.blocks) (ι : M.MIdx s.1 b c) (ι' : M.MIdx s'.1 b c')
    (j j₀ : Fin (M.size b)) (k : Fin (M.size c)) (k' : Fin (M.size c')) :
    ML.basisRow V ⟨s, b, c, ι, j₀, k⟩ ⟨s', b, c', ι', j₀, k'⟩ =
      ML.basisRow V ⟨s, b, c, ι, j, k⟩ ⟨s', b, c', ι', j, k'⟩ := by
  unfold basisRow
  rw [← ML.basisVec_leftUnit b j₀ j s c ι k, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ML.basisCoef_leftUnit]
  simp

/-- **The probe row of the identity matrix of one letter on its own line**: at the basis index of the line with the
indices `(j, k)` and the output units `(b, j')`, `(c, k')`, the indicator of `j = j'` and `k = k'`. -/
theorem mrow_one_line (sl : Σ a : Fin R.letters, Fin (R.readerCount a)) {w : List (Fin R.letters)}
    (ew : SelWord.letters [sl] = w) (b c : Fin M.blocks) (hb : M.leftOf [sl] c = some b) (j j' : Fin (M.size b))
    (k k' : Fin (M.size c)) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) [sl] ew c
        ⟨w, ⟨⟨[sl], ew⟩, b, c, M.lineIdx [sl] b c hb, j, k⟩⟩ ⟨b, j'⟩ ⟨c, k'⟩ = if j = j' ∧ k = k' then 1 else 0 := by
  subst ew
  rw [ML.mrow_mk]
  simp only [↓reduceIte, hb, ↓reduceDIte]
  unfold basisRow
  rw [Matrix.one_mulVec, ML.basisCoef_basisVec]
  by_cases h : j = j' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (⟨⟨[sl], rfl⟩, b, c, M.lineIdx [sl] b c hb, j, k⟩ : M.BasisIdx [sl.1]) =
        ⟨⟨[sl], rfl⟩, b, c, M.lineIdx [sl] b c hb, j', k'⟩ := by
      intro he
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at he
      exact h he
    simp only [h', h, ↓reduceIte]

/-- **A tensor step with the identity matrix of a line on the right** (Section 14: `L' Q` relabels the left blocks of
`Q` bijectively): the probe row of a right-linear matrix, contracted with the probe row of the identity of a line at
its column, vanishes exactly when the probe row of the matrix at the left block of the line does. -/
theorem tensP_oneRight_ne_zero_iff {u w : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim u) L.K)
    (hV : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) w) V)
    (sw : SelWord R) (ew : sw.letters = w) (sd : Σ a : Fin R.letters, Fin (R.readerCount a))
    {wd : List (Fin R.letters)} (ed : SelWord.letters [sd] = wd) (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [sd] c = some c₂) :
    M.tensP hsize u wd c₂ (ML.mrow V sw ew c₂)
        (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim wd) (R.Reg × WordIdx R.letterDim wd) L.K) [sd] ed c) ≠ 0 ↔
      ML.mrow V sw ew c₂ ≠ 0 := by
  subst ed
  constructor
  · intro hG h0
    rw [h0, M.tensP_zero_left] at hG
    exact hG rfl
  · intro hX hG
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hX
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hp
    obtain ⟨q, hpoq⟩ := Function.ne_iff.mp ho
    obtain ⟨hpu, hq, hb⟩ := ML.mrow_ne_zero V sw ew c₂ p o q hpoq
    obtain ⟨u', p⟩ := p
    change u' = u at hpu
    subst hpu
    obtain ⟨qc, qk⟩ := q
    change qc = c₂ at hq
    subst hq
    obtain ⟨ob, oj⟩ := o
    rw [ML.mrow_mk] at hpoq
    simp only [↓reduceIte, hb, ↓reduceDIte] at hpoq
    obtain ⟨s, b, c', ι, j, k⟩ := p
    rw [ML.basisRow_rightProj hV s b c' ι j k ⟨⟨sw, ew⟩, ob, qc, M.lineIdx sw ob qc hb, oj, qk⟩] at hpoq
    obtain ⟨hcc, hkk⟩ := rightProj_ne_zero (left_ne_zero_of_mul hpoq)
    change c' = qc at hcc
    subst hcc
    change k = qk at hkk
    subst hkk
    have hval := right_ne_zero_of_mul hpoq
    rw [← ML.basisRow_rightLin_indep V hV s ⟨sw, ew⟩ b ob c' ι (M.lineIdx sw ob c' hb) j oj k ⟨0, hsize c'⟩] at hval
    apply hval
    have hG' := congrFun (congrFun (congrFun hG ⟨u' ++ SelWord.letters [sd], M.basisOfPair ⟨s,
      (⟨[sd], rfl⟩ : SelOver R (SelWord.letters [sd])),
      b, c', c, ι, M.lineIdx [sd] c' c hc₂, j, ⟨0, hsize c⟩⟩⟩) ⟨ob, oj⟩) ⟨c, ⟨0, hsize c⟩⟩
    rw [tensP_pair, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Finset.sum_eq_single ⟨0, hsize c'⟩] at hG'
    · unfold MoritaLines.pairLeft MoritaLines.pairRight at hG'
      rw [ML.mrow_one_line sd rfl c' c hc₂ ⟨0, hsize c'⟩ ⟨0, hsize c'⟩ ⟨0, hsize c⟩ ⟨0, hsize c⟩] at hG'
      simp only [and_self, ↓reduceIte, mul_one] at hG'
      rw [ML.mrow_mk] at hG'
      simpa only [↓reduceIte, hb, ↓reduceDIte] using hG'
    · intro m _ hm
      unfold MoritaLines.pairRight
      rw [ML.mrow_one_line sd rfl c' c hc₂ ⟨0, hsize c'⟩ m ⟨0, hsize c⟩ ⟨0, hsize c⟩,
        ite_eq_right_iff.mpr (fun h => absurd h.1.symm hm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **A tensor step with the identity matrix of a line on the left** (Section 14: `P ⊗ L` at the right block `b` has the
multiplicities of `P` at the right block `c`): the probe row of the identity of a line, contracted with the probe row
of a left-linear matrix, is nonzero exactly when the line has a left block at the left block of the column and the
probe row of the matrix is nonzero. -/
theorem tensP_oneLeft_ne_zero_iff {u w : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim u) L.K) (hV : R.TwistedBy laws 1 V)
    (sw : SelWord R) (ew : sw.letters = w) (sf : Σ a : Fin R.letters, Fin (R.readerCount a))
    {wf : List (Fin R.letters)} (ef : SelWord.letters [sf] = wf) (c c₁ : Fin M.blocks)
    (hc₁ : M.leftOf sw c = some c₁) :
    M.tensP hsize wf u c₁
        (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim wf) (R.Reg × WordIdx R.letterDim wf) L.K) [sf] ef c₁)
        (ML.mrow V sw ew c) ≠ 0 ↔
      (∃ b, M.leftOf [sf] c₁ = some b) ∧ ML.mrow V sw ew c ≠ 0 := by
  subst ef
  constructor
  · intro hG
    refine ⟨?_, fun h0 => ?_⟩
    · rcases hb : M.leftOf [sf] c₁ with _ | b
      · rw [ML.mrow_eq_zero_of_leftOf _ [sf] rfl c₁ hb, M.tensP_zero_left] at hG
        exact absurd rfl hG
      · exact ⟨b, rfl⟩
    · rw [h0, M.tensP_zero_right] at hG
      exact hG rfl
  · rintro ⟨⟨b, hb⟩, hX⟩ hG
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hX
    obtain ⟨o, ho⟩ := Function.ne_iff.mp hp
    obtain ⟨q, hpoq⟩ := Function.ne_iff.mp ho
    obtain ⟨hpu, hq, hbo⟩ := ML.mrow_ne_zero V sw ew c p o q hpoq
    obtain ⟨u', p⟩ := p
    change u' = u at hpu
    subst hpu
    obtain ⟨qc, qk⟩ := q
    change qc = c at hq
    subst hq
    obtain ⟨ob, oj⟩ := o
    change M.leftOf sw qc = some ob at hbo
    have hob : ob = c₁ := Option.some.inj (hbo.symm.trans hc₁)
    subst hob
    rw [ML.mrow_mk] at hpoq
    simp only [↓reduceIte, hbo, ↓reduceDIte] at hpoq
    obtain ⟨s, b₂, c', ι, j, k⟩ := p
    obtain ⟨hb₂, hj⟩ := ML.basisRow_leftLin_proj V hV _ _ hpoq
    change b₂ = ob at hb₂
    subst hb₂
    change j = oj at hj
    subst hj
    rw [← ML.basisRow_leftLin_indep V hV s ⟨sw, ew⟩ b₂ c' qc ι (M.lineIdx sw b₂ qc hbo) j ⟨0, hsize b₂⟩ k qk] at hpoq
    apply hpoq
    have hG' := congrFun (congrFun (congrFun hG ⟨SelWord.letters [sf] ++ u', M.basisOfPair
      ⟨(⟨[sf], rfl⟩ : SelOver R (SelWord.letters [sf])), s,
      b, b₂, c', M.lineIdx [sf] b b₂ hb, ι, ⟨0, hsize b⟩, k⟩⟩) ⟨b, ⟨0, hsize b⟩⟩) ⟨qc, qk⟩
    rw [tensP_pair, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Finset.sum_eq_single ⟨0, hsize b₂⟩] at hG'
    · unfold MoritaLines.pairLeft MoritaLines.pairRight at hG'
      rw [ML.mrow_one_line sf rfl b b₂ hb ⟨0, hsize b⟩ ⟨0, hsize b⟩ ⟨0, hsize b₂⟩ ⟨0, hsize b₂⟩] at hG'
      simp only [and_self, ↓reduceIte, one_mul] at hG'
      rw [ML.mrow_mk] at hG'
      simpa only [↓reduceIte, hbo, ↓reduceDIte, Pi.zero_apply] using hG'
    · intro m _ hm
      unfold MoritaLines.pairLeft
      rw [ML.mrow_one_line sf rfl b b₂ hb ⟨0, hsize b⟩ ⟨0, hsize b⟩ ⟨0, hsize b₂⟩ m,
        ite_eq_right_iff.mpr (fun h => absurd h.2.symm hm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

end MultLines

/-! ## The output selections of a word subdivision on an untyped alphabet -/

section StripWords

/-- **The output selected word of a word subdivision on an untyped alphabet**: the far selections, the selected word
of the child and the dual selections, the dual ones listed from the outside in (as `stripSel`). -/
def stripSelL {n : ℕ} {readers : Fin n → ℕ} : TSel readers → TSel readers → TSel readers → TSel readers
  | f :: fs, d :: ds, sC => [f] ++ (stripSelL fs ds sC ++ [d])
  | _, _, sC => sC

/-- The output selected word of a word subdivision is the far selections, the child's selected word and the dual
selections read from the inside out. -/
theorem stripSelL_eq {n : ℕ} {readers : Fin n → ℕ} : ∀ (fs ds sC : TSel readers), fs.length = ds.length →
    stripSelL fs ds sC = fs ++ (sC ++ ds.reverse)
  | [], [], sC, _ => by simp [stripSelL]
  | f :: fs, d :: ds, sC, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [stripSelL, stripSelL_eq fs ds sC h, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

variable {R₀ : RecordDatum L} {α π : Type} (far dualL : α → Fin R₀.letters) (nextPort : α → π → π)
  {readers : Fin R₀.letters → ℕ}

/-- The strip selection of selections with the far letters, the dual letters and `Y` has the letters of the strip
output. -/
theorem letters_stripSelL : ∀ (W : List α) (Q : π) (fs ds sC : TSel readers) (Y : List (Fin R₀.letters)),
    fs.letters = W.map far → ds.letters = W.map dualL → sC.letters = Y →
    (stripSelL fs ds sC).letters = stripOut far dualL nextPort W Q Y
  | [], _, [], [], _, _, _, _, hC => hC
  | a :: W, Q, f :: fs, d :: ds, sC, Y, hf, hd, hC => by
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at hf hd
      simp only [stripSelL, stripOut, TSel.letters, List.map_append, List.map_cons, List.map_nil, hf.1, hd.1]
      have := letters_stripSelL W (nextPort a Q) fs ds sC Y hf.2 hd.2 hC
      simp only [TSel.letters] at this
      rw [this]
  | [], _, _ :: _, _, _, _, hf, _, _ => by simp at hf
  | [], _, [], _ :: _, _, _, _, hd, _ => by simp at hd
  | _ :: _, _, [], _, _, _, hf, _, _ => by simp at hf
  | _ :: _, _, _ :: _, [], _, _, _, hd, _ => by simp at hd

variable {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))

/-- **The labels of the child inside the labels of a nested word subdivision** (as `nestCLab`, for the labels of the
expressions at the lifts). -/
def nestCLabL : ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)}
    (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y),
    Expr.Labels R.Perms readers (nestStrip far dualL nextPort gate W Q C) → Expr.Labels R.Perms readers C
  | [], _, _, _, ℓ => ℓ
  | a :: W, Q, _, C, ℓ => nestCLabL W (nextPort a Q) C ℓ.2.2.2.2.2.1

/-- The labels of the child inside the labels of the nested subdivision built from them are those labels. -/
theorem nestCLabL_nestLabL (gl : ∀ a Q, Expr.Labels R.Perms readers (gate a Q)) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)} (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms readers C),
      nestCLabL far dualL nextPort gate W Q C (nestLabL (R := R) far dualL nextPort gate gl W Q C ℓC) = ℓC
  | [], _, _, _, _ => rfl
  | a :: W, Q, _, C, ℓC => nestCLabL_nestLabL gl W (nextPort a Q) C ℓC

/-- **The letters of a word with their ports satisfy a predicate**, the port moving to the next port at each letter. -/
def GoodWord {α π : Type} (nextPort : α → π → π) (good : α → π → Prop) : List α → π → Prop
  | [], _ => True
  | a :: W, Q => good a Q ∧ GoodWord nextPort good W (nextPort a Q)

end StripWords

/-! ## Selected words at the lifts -/

namespace LiftedLetters

section Sel

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **Every selected word of a typed word is the selected word of a selected word of the untyped word.** -/
theorem exists_selWord : ∀ (u : List (Fin n)) (l : H) (sw : SelWord R), sw.letters = T.word u l →
    ∃ tw : TSel readers, tw.letters = u ∧ T.selWord readers hreaders tw l = sw
  | [], _, [], _ => ⟨[], rfl, rfl⟩
  | [], _, _ :: _, h => by simp [LiftedLetters.word, SelWord.letters] at h
  | _ :: _, _, [], h => by simp [LiftedLetters.word, SelWord.letters] at h
  | a :: u, l, ⟨x, i⟩ :: sw, h => by
      have h' : x = T.lo l a ∧ SelWord.letters sw = T.word u (T.σ a * l) := by
        simpa [LiftedLetters.word, SelWord.letters] using h
      obtain ⟨rfl, hsw⟩ := h'
      obtain ⟨tw, htw, e⟩ := exists_selWord u (T.σ a * l) sw hsw
      refine ⟨⟨a, finCongr (hreaders l a) i⟩ :: tw, ?_, ?_⟩
      · change a :: TSel.letters tw = a :: u
        rw [htw]
      · change ⟨T.lo l a, finCongr (hreaders l a).symm (finCongr (hreaders l a) i)⟩ ::
          T.selWord readers hreaders tw (T.σ a * l) = ⟨T.lo l a, i⟩ :: sw
        rw [e]
        simp

/-- **Selected words with the same untyped letters and the same selected word at a lift are equal.** -/
theorem selWord_inj : ∀ (tw tw' : TSel readers) (l : H), tw.letters = tw'.letters →
    T.selWord readers hreaders tw l = T.selWord readers hreaders tw' l → tw = tw'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | ⟨a, i⟩ :: tw, ⟨a', i'⟩ :: tw', l, h, e => by
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      change (⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: T.selWord readers hreaders tw (T.σ a * l) : SelWord R) =
        ⟨T.lo l a, finCongr (hreaders l a).symm i'⟩ :: T.selWord readers hreaders tw' (T.σ a * l) at e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      have hi : i = i' := (finCongr (hreaders l a).symm).injective (eq_of_heq (Sigma.mk.inj e1).2)
      rw [hi, selWord_inj tw tw' (T.σ a * l) h e2]

/-- **A move by a slot permutation at a lift is undone by the inverse permutation at that lift.** -/
theorem moveSel_inv_moveSel (g : R.Perms) : ∀ (l : H) (tw : TSel readers),
    T.moveSel readers hreaders g⁻¹ l (T.moveSel readers hreaders g l tw) = tw
  | _, [] => rfl
  | l, ⟨a, i⟩ :: rest => by
      change (⟨a, finCongr (hreaders l a) (R.readerAct g⁻¹ (T.lo l a) (finCongr (hreaders l a).symm
          (finCongr (hreaders l a) (R.readerAct g (T.lo l a) (finCongr (hreaders l a).symm i)))))⟩ :
            Σ a, Fin (readers a)) ::
          T.moveSel readers hreaders g⁻¹ (T.σ a * l) (T.moveSel readers hreaders g (T.σ a * l) rest) = ⟨a, i⟩ :: rest
      rw [moveSel_inv_moveSel g (T.σ a * l) rest]
      simp

/-- The readers of a typed word at positions are its transported readers read back in its coordinates. -/
theorem selAt_eq_selAtL (laws : R.Laws) (u : List (Fin n)) (l : H) (p : ℕ → ℕ) :
    R.selAt laws (T.word u l) p = (T.selAtL laws u l p).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u l))
      (Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u l)) := by
  unfold selAtL
  rw [Matrix.submatrix_submatrix]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

/-- **The output selected word of the outer identities of one letter**, split at the far letter at the lift of the
output, the selected word of the rest at the lift after it, and the dual letter at the left lift of its letter. -/
theorem selWord_outer_split (ρ : H) (fa da : Fin n) (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers)
    {wX : List (Fin n)} (htX : tX.letters = wX) :
    T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) =
      [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
        finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] ++
      (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
        [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) := by
  have e1 := T.selWord_append readers hreaders [⟨fa, i⟩] (tX ++ [⟨da, j⟩])
    (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) (leftLift T.σ wX (leftLift T.σ [da] ρ))
    (by rw [← leftLift_append]; exact (wordPerm_mul_leftLift_append T.σ [fa] (wX ++ [da]) ρ).symm)
  have e2 := T.selWord_append readers hreaders tX [⟨da, j⟩] (leftLift T.σ wX (leftLift T.σ [da] ρ))
    (leftLift T.σ [da] ρ) (by rw [htX, wordPerm_mul_leftLift])
  rw [e1, e2]
  rfl

/-- The move of a selected word at a lift, letter by letter. -/
theorem moveSel_cons (g : R.Perms) (l : H) (a : Fin n) (i : Fin (readers a)) (tw : TSel readers) :
    T.moveSel readers hreaders g l (⟨a, i⟩ :: tw) =
      ⟨a, finCongr (hreaders l a) (R.readerAct g (T.lo l a) (finCongr (hreaders l a).symm i))⟩ ::
        T.moveSel readers hreaders g (T.σ a * l) tw := rfl

/-- **The dual selections of a word subdivision at the lifts, from the outside in**: each dual letter at the left
lift of its letter, the right lift moving to that left lift for the next letter. -/
def dualSelL : TSel readers → H → SelWord R
  | [], _ => []
  | ⟨a, i⟩ :: ds, ρ => ⟨T.lo (leftLift T.σ [a] ρ) a, finCongr (hreaders (leftLift T.σ [a] ρ) a).symm i⟩ ::
      dualSelL ds (leftLift T.σ [a] ρ)

end Sel

/-! ## The probe rows of the nodes at the lifts -/

section Nodes

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **Whether a probe row at the lifts vanishes depends neither on the input list nor on the input lift**: the value
after the list `α_h A_s` is the value at the list `1` after an invertible matrix on the input
(`typedVal_eq_mul_twistMat`). -/
theorem mrow_typedVal_ne_zero_iff (hA : TwistLaws R A act) (lin lin' ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h h' : R.Perms) (s s' : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s) sv ev c ≠ 0 ↔
      ML.mrow (T.typedVal laws mat A readers hreaders lin' ρ e ℓ h' s') sv ev c ≠ 0 := by
  rw [Ne, Ne, T.typedVal_eq_mul_twistMat hA lin ρ e ℓ h s, T.typedVal_eq_mul_twistMat hA lin' ρ e ℓ h' s',
    ML.mrow_mul_eq_zero_iff _ _ _ (T.twistMat_mul_inv (laws := laws) hA u _ lin h s),
    ML.mrow_mul_eq_zero_iff _ _ _ (T.twistMat_mul_inv (laws := laws) hA u _ lin' h' s')]

omit T in
include laws in
/-- **The inverse of a stored list** (Section 14): `(α_g A_t)(α_(t⁻¹ g⁻¹) A_(t⁻¹)) = 1`. -/
theorem storedList_mul_inv (hA : TwistLaws R A act) (g : R.Perms) (t : H) :
    storedList R A g t * storedList R A (act t⁻¹ g⁻¹) t⁻¹ = 1 := by
  rw [storedList_mul laws hA, RecordDatum.act_act laws hA, mul_inv_cancel, RecordDatum.one_act laws hA,
    mul_inv_cancel, storedList, laws.slotAction_one, hA.one, Matrix.mul_one]

/-- **After the list inverse to its stored list a node is left linear** (Lemma 13.19 and Section 14: the value of a
node at
a right lift twists the left multiplications by its stored list `α_g A_t`, a multiplicative matrix, and the list
`α_h A_s` moves them back). -/
theorem typedVal_twistedBy_one (hA : TwistLaws R A act) (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H)
    (hinv : storedList R A (Expr.top e ℓ) (nodeTwist T.σ u v ρ) * (R.slotAction h * A s) = 1) :
    R.TwistedBy laws 1 (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s) := by
  have hψ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have key : R.TwistedBy laws 1 (T.unitL laws mat A readers hreaders ρ e ℓ *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
    intro x
    have h1 := T.unitL_twistedBy (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ e ℓ
      ((R.slotAction h * A s) *ᵥ x)
    have h2 : (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *ᵥ ((R.slotAction h * A s) *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec]
      exact (congrArg (· *ᵥ x) hinv).trans (Matrix.one_mulVec x)
    have h3 : ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
        (leftMulR (R.regAlgebra laws) ((R.slotAction h * A s) *ᵥ x) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, R.leftMul_of_mul_eq laws hψ]
    rw [Matrix.one_mulVec, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h1, h2, Matrix.mul_assoc]
  unfold typedVal
  exact key.submatrix _ _

/-- **The value of a consistent identity at the lifts** is its input list, renumbered. -/
theorem typedVal_id (hA : TwistLaws R A act) (lin ρ : H) (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) ℓ) (h : R.Perms)
    (s : H) :
    T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ h s =
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w (leftLift T.σ w ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w lin)) := by
  unfold typedVal
  rw [T.unitL_id hA ρ w ℓ hc, Matrix.one_mul]

/-- **A consistent identity at the list `1`, read from the left lift of its word, is the identity matrix.** -/
theorem typedVal_id_one (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) ℓ) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ w ρ) ρ (Expr.id w) ℓ 1 1 = 1 := by
  rw [T.typedVal_id hA _ ρ w ℓ hc, laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- **A consistent identity after the list `α_g A_t` carries the readers of its word** from the input lift to the
output lift `d`, `t = d⁻¹ lin`, at the positions moved by `g` (Lemma 13.27; `selAtL_twist`). -/
theorem typedVal_id_mul_selAt (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (lin ρ : H) (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) ℓ) (g : R.Perms)
    (t : H) (ht : (leftLift T.σ w ρ)⁻¹ * lin = t) (P : ℕ → ℕ) :
    T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ g t * R.selAt laws (T.word w lin) P =
      R.selAt laws (T.word w (leftLift T.σ w ρ)) (R.movePos g (T.word w (leftLift T.σ w ρ)) P) *
        T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ g t := by
  rw [T.typedVal_id hA lin ρ w ℓ hc, T.selAt_eq_selAtL laws w lin, T.selAt_eq_selAtL laws w (leftLift T.σ w ρ),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, T.selAtL_twist hA hT hR g t w lin (leftLift T.σ w ρ) ht P]

/-- **The probe row of a consistent identity after the list `α_g A_t` reads the selected word moved back by `g` at the
input lift** (Lemma 13.27 and Section 14: `A_t` carries the readers of a selected word to the output lift with their
slots and `α_g` moves the slots): a nonzero entry at the output selected word `tw` read at the lift `d` of the output
sits at the selected word `tw` moved by `g⁻¹` at `d`, read at the input lift. -/
theorem mrow_typedVal_id_support (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (lin ρ : H) (w : List (Fin n)) (d : H) (hd : d = leftLift T.σ w ρ)
    (ℓ : Expr.Labels R.Perms readers (Expr.id (S := S) w))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.id w) ℓ) (g : R.Perms)
    (t : H) (ht : d⁻¹ * lin = t) (tw : TSel readers) (htw : tw.letters = w)
    (ev : (T.selWord readers hreaders tw d).letters = T.word w (leftLift T.σ w ρ)) (c : Fin M.blocks)
    (p : Σ w' : List (Fin R.letters), M.BasisIdx w') (o q : M.UnitIdx)
    (hne : ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ g t)
      (T.selWord readers hreaders tw d) ev c p o q ≠ 0) :
    p.2.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders g⁻¹ d tw) lin := by
  subst hd
  obtain ⟨hpu, -, -⟩ := ML.mrow_ne_zero _ _ _ c p o q hne
  obtain ⟨w', p⟩ := p
  change w' = T.word w lin at hpu
  subst hpu
  obtain ⟨tp, htp, hp⟩ := T.exists_selWord readers hreaders w lin p.1.1 p.1.2
  rw [ML.mrow_mk] at hne
  split_ifs at hne with hq hb
  · unfold MultLines.basisRow at hne
    have hsel : T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ g t *ᵥ M.basisVec hsize p =
        R.selAt laws (T.word w (leftLift T.σ w ρ)) (R.movePos g (T.word w (leftLift T.σ w ρ)) (R.posOf p.1.1)) *ᵥ
          (T.typedVal laws mat A readers hreaders lin ρ (Expr.id w) ℓ g t *ᵥ M.basisVec hsize p) := by
      conv_lhs => rw [← ML.selAt_basisVec p]
      rw [Matrix.mulVec_mulVec, T.typedVal_id_mul_selAt hA hT hR lin ρ w ℓ hc g t ht, ← Matrix.mulVec_mulVec]
    have hs₀ : (T.selWord readers hreaders (T.moveSel readers hreaders g (leftLift T.σ w ρ) tp)
        (leftLift T.σ w ρ)).letters = T.word w (leftLift T.σ w ρ) :=
      T.letters_selWord readers hreaders _ _ (by rw [T.letters_moveSel, htp])
    have hpos : R.movePos g (T.word w (leftLift T.σ w ρ)) (R.posOf p.1.1) =
        R.posOf (T.selWord readers hreaders (T.moveSel readers hreaders g (leftLift T.σ w ρ) tp)
          (leftLift T.σ w ρ)) := by
      rw [← hp, T.posOf_selWord, T.posOf_selWord, T.pos_moveSel readers hreaders g _ tp htp]
    rw [hsel, hpos, ML.basisCoef_selAt ⟨_, hs₀⟩] at hne
    split_ifs at hne with hr
    · have h1 : T.selWord readers hreaders tw (leftLift T.σ w ρ) =
          T.selWord readers hreaders (T.moveSel readers hreaders g (leftLift T.σ w ρ) tp) (leftLift T.σ w ρ) :=
        congrArg Subtype.val hr
      have h2 := T.selWord_inj readers hreaders tw _ (leftLift T.σ w ρ) (by rw [T.letters_moveSel, htw, htp]) h1
      rw [h2, T.moveSel_inv_moveSel, hp]
    · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- The probe rows at the lifts at equal input lifts. -/
theorem mrow_typedVal_lin_congr {lin lin' : H} (hl : lin = lin') (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (sv : SelWord R)
    (ev : sv.letters = T.word v (leftLift T.σ v ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s) sv ev c =
      ML.mrow (T.typedVal laws mat A readers hreaders lin' ρ e ℓ h s) sv ev c := by
  subst hl
  rfl

/-- **The outer identities of one letter of a word subdivision at the lifts** (Section 14: `T_c` is the column `t_b`
tensored with a nonzero map): the probe row of `I_(L') ⊗ X ⊗ I_(Lᵛ)` at any input list, at the output selected word
`[⟨fa, i⟩] ++ tX ++ [⟨da, j⟩]` of line letters at the left lift of the output and the column `c`, is nonzero exactly
when
the dual line has a left block `c₂` at `c`, the selected word of `X` a left block `c₁` at `c₂`, the far line a left
block at `c₁`, and the probe row of `X` at the list `1` at `c₂` is nonzero. Read at the list inverse to the stored list
of `X ⊗ I`, the far identity is at the list `1` and the rest is left linear (`tensP_oneLeft_ne_zero_iff`); the rest at
the list `1` has the dual identity at the list `1` and `X` right linear (`tensP_oneRight_ne_zero_iff`). -/
theorem mrow_outer_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {uX wX : List (Fin n)}
    (X : Expr S uX wX) (fa da : Fin n)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor X (Expr.id [da]))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (ev : (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩]))
      (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)).letters =
        T.word ([fa] ++ (wX ++ [da])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ))
    (lin : H) (h : R.Perms) (s : H) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))
        ℓ h s) (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ))
        ev c ≠ 0 ↔
      ∃ c₂ c₁ b, M.leftOf [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩] c =
          some c₂ ∧
        M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ = some c₁ ∧
        M.leftOf [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
          finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] c₁ = some b ∧
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) X
          ℓ.2.2.2.1 1 1) (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂ ≠ 0 := by
  -- the output selected word split at the far letter, the selected word of `X` and the dual letter
  have hsplit : T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) =
      [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
        finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] ++
      (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
        [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) :=
    T.selWord_outer_split readers hreaders ρ fa da i j tX htX
  have ev' := hsplit ▸ ev
  have hlines := fun x hx => hl x (hsplit ▸ hx)
  rw [ML.mrow_congr_sel _ hsplit ev ev']
  -- the list inverse to the stored list of `X ⊗ I`
  have hinv := storedList_mul_inv (laws := laws) hA (Expr.top (Expr.tensor X (Expr.id [da])) ℓ.2.2)
    (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)
  rw [T.mrow_typedVal_ne_zero_iff ML hA lin (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ *
    (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹) ρ _ ℓ h
    (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ (Expr.top (Expr.tensor X (Expr.id [da])) ℓ.2.2)⁻¹) s
    (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹]
  have ev₁ : SelWord.letters [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
      finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] =
      T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) := by
    rw [← leftLift_append]
    rfl
  have evX : (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))).letters =
      T.word wX (leftLift T.σ wX (leftLift T.σ [da] ρ)) := T.letters_selWord readers hreaders tX _ htX
  have ev₂ : SelWord.letters (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) =
      T.word (wX ++ [da]) (leftLift T.σ (wX ++ [da]) ρ) := by
    rw [SelWord.letters_append, evX, T.word_append' wX [da] _ (leftLift T.σ [da] ρ)
      (wordPerm_mul_leftLift_append T.σ wX [da] ρ).symm, leftLift_append]
    rfl
  rcases hc₁ : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) c with _ | c₁
  · -- no left block at the column: both sides vanish
    rw [ML.mrow_eq_zero_of_leftOf _ _ ev' c (by rw [MoritaLines.leftOf_append, hc₁]; rfl)]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro c₂ c₁ b h₂ h₁ _ _
    rw [MoritaLines.leftOf_append, h₂] at hc₁
    simp [h₁] at hc₁
  · rw [T.mrow_typedVal_tensor ML hA hT ρ (Expr.id [fa]) (Expr.tensor X (Expr.id [da])) ℓ hc _ _ _ _ ev₁ ev₂
        (fun x hx => hlines x (List.mem_append_left _ hx)) (fun x hx => hlines x (List.mem_append_right _ hx)) ev' c c₁
        hc₁]
    have hlin' : leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ =
        leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ) := by
      simp only [leftLift, nodeTwist, wordPerm_append]
      group
    have hh : Expr.top (Expr.tensor X (Expr.id [da])) ℓ.2.2 * act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)
        (act (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ)⁻¹ (Expr.top (Expr.tensor X (Expr.id [da])) ℓ.2.2)⁻¹) = 1 := by
      rw [RecordDatum.act_act laws hA, mul_inv_cancel, RecordDatum.one_act laws hA, mul_inv_cancel]
    rw [hlin', hh, mul_inv_cancel (nodeTwist T.σ (uX ++ [da]) (wX ++ [da]) ρ),
      T.typedVal_id_one hA (leftLift T.σ (wX ++ [da]) ρ) [fa] ℓ.2.1 hc.1,
      ML.tensP_oneLeft_ne_zero_iff _ (T.typedVal_twistedBy_one hA _ ρ _ ℓ.2.2 _ _ hinv) _ ev₂ _ ev₁ c c₁ hc₁,
      T.mrow_typedVal_ne_zero_iff ML hA _ (leftLift T.σ (uX ++ [da]) ρ * 1) ρ _ ℓ.2.2 _ 1 _ 1]
    rw [MoritaLines.leftOf_append] at hc₁
    rcases hc₂ : M.leftOf [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩] c
      with _ | c₂
    · rw [hc₂] at hc₁
      exact absurd hc₁ (by simp)
    · rw [hc₂] at hc₁
      change M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ = some c₁ at hc₁
      rw [T.mrow_typedVal_tensor ML hA hT ρ X (Expr.id [da]) ℓ.2.2 hc.2.1 1 1 _ _ evX rfl
        (fun x hx => hlines x (List.mem_append_right _ (List.mem_append_left _ hx)))
        (fun x hx => hlines x (List.mem_append_right _ (List.mem_append_right _ hx))) ev₂ c c₂ hc₂]
      have hlinX : leftLift T.σ (uX ++ [da]) ρ * 1 = leftLift T.σ uX (leftLift T.σ [da] ρ) := by
        rw [mul_one, leftLift_append]
      have hlinD : leftLift T.σ [da] ρ * 1 = leftLift T.σ [da] ρ := mul_one _
      have hhX : Expr.top (Expr.id (S := S) [da]) ℓ.2.2.2.2 * act (nodeTwist T.σ [da] [da] ρ) 1 = 1 := by
        rw [RecordDatum.act_one_right laws hA, mul_one]
        exact hc.2.1.2.1
      rw [hlinX, hlinD, hhX, nodeTwist_self, mul_one, T.typedVal_id_one hA ρ [da] ℓ.2.2.2.2 hc.2.1.2.1,
        ML.tensP_oneRight_ne_zero_iff _ (T.typedVal_twistedRL (laws := laws) (mat := mat) (hreaders := hreaders) hA
          (leftLift T.σ [da] ρ) X ℓ.2.2.2.1).right _ evX _ (wd := T.word [da] (leftLift T.σ [da] ρ)) rfl c c₂ hc₂]
      constructor
      · rintro ⟨⟨b, hb⟩, hX⟩
        exact ⟨c₂, c₁, b, rfl, hc₁, hb, hX⟩
      · rintro ⟨c₂', c₁', b, h₂, h₁, hb, hX⟩
        obtain rfl : c₂ = c₂' := Option.some.inj h₂
        obtain rfl : c₁' = c₁ := Option.some.inj (h₁.symm.trans hc₁)
        exact ⟨⟨b, hb⟩, hX⟩

/-- **The outer identities at the lifts read the far letter at its slot moved back by the top label of the rest, at
the input lift, and the dual letter at its own slot** (Section 14, the selected lines of `L'` and `Lᵛ`): a nonzero
entry of the probe row of `I_(L') ⊗ X ⊗ I_(Lᵛ)` at the list `1`, at the output selected word
`[⟨fa, i⟩] ++ tX ++ [⟨da, j⟩]`, sits at a selected word with the far slot of `⟨fa, i⟩` moved by the inverse of the top
label of `X` at the lift of the output, read at the lift of the input, first, and the dual letter at its slot last. -/
theorem mrow_outer_support (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {uX wX : List (Fin n)} (X : Expr S uX wX) (fa da : Fin n)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) [fa]) (Expr.tensor X (Expr.id [da]))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (ev : (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩]))
      (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)).letters =
        T.word ([fa] ++ (wX ++ [da])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ))
    (c : Fin M.blocks) (P : Σ w : List (Fin R.letters), M.BasisIdx w) (o q : M.UnitIdx)
    (hne : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ρ
      (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ 1 1)
      (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)) ev c P o q
      ≠ 0) :
    ∃ σ : SelWord R, P.2.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders (Expr.top X ℓ.2.2.2.1)⁻¹
        (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) [⟨fa, i⟩]) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
      (σ ++ T.selWord readers hreaders [⟨da, j⟩] (leftLift T.σ [da] ρ)) := by
  have hsplit : T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) =
      [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
        finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] ++
      (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
        [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) :=
    T.selWord_outer_split readers hreaders ρ fa da i j tX htX
  have ev' := hsplit ▸ ev
  have hlines := fun x hx => hl x (hsplit ▸ hx)
  rw [ML.mrow_congr_sel _ hsplit ev ev',
    T.mrow_typedVal_lin_congr ML (mul_one (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)).symm] at hne
  have ev₁ : SelWord.letters [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
      finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] =
      T.word [fa] (leftLift T.σ [fa] (leftLift T.σ (wX ++ [da]) ρ)) := by
    rw [← leftLift_append]
    rfl
  have evX : (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))).letters =
      T.word wX (leftLift T.σ wX (leftLift T.σ [da] ρ)) := T.letters_selWord readers hreaders tX _ htX
  have ev₂ : SelWord.letters (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) =
      T.word (wX ++ [da]) (leftLift T.σ (wX ++ [da]) ρ) := by
    rw [SelWord.letters_append, evX, T.word_append' wX [da] _ (leftLift T.σ [da] ρ)
      (wordPerm_mul_leftLift_append T.σ wX [da] ρ).symm, leftLift_append]
    rfl
  rcases hc₁ : M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)) ++
      [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]) c with _ | c₁
  · rw [ML.mrow_eq_zero_of_leftOf _ _ ev' c (by rw [MoritaLines.leftOf_append, hc₁]; rfl)] at hne
    exact absurd rfl hne
  rw [T.mrow_typedVal_tensor ML hA hT ρ (Expr.id [fa]) (Expr.tensor X (Expr.id [da])) ℓ hc _ _ _ _ ev₁ ev₂
      (fun x hx => hlines x (List.mem_append_left _ hx)) (fun x hx => hlines x (List.mem_append_right _ hx)) ev' c c₁
      hc₁] at hne
  -- the index splits at the far letter
  obtain ⟨w', r⟩ := P
  have hw : w' = T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * 1) ++
      T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ * 1) := by
    by_contra hw
    unfold MoritaLines.tensP at hne
    simp only [hw, ↓reduceDIte] at hne
    exact hne rfl
  subst hw
  obtain ⟨m, h₁, h₂⟩ := MultLines.tensP_ne_zero_pair c₁ _ _ r o q hne
  -- the far letter
  have hfar := T.mrow_typedVal_id_support ML hA hT hR (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * 1)
    (leftLift T.σ (wX ++ [da]) ρ) [fa] (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) (leftLift_append T.σ [fa] (wX ++ [da]) ρ)
    ℓ.2.1 hc.1 _ _ (by simp only [leftLift, nodeTwist, wordPerm_append]; group) [⟨fa, i⟩] rfl ev₁ c₁ _ o ⟨c₁, m⟩ h₁
  have hfar' : (M.pairOfBasis r).1.1 = T.selWord readers hreaders (T.moveSel readers hreaders
      (Expr.top X ℓ.2.2.2.1)⁻¹ (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) [⟨fa, i⟩])
      (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) := by
    refine hfar.trans ?_
    rw [T.top_tensor_id_right laws hA ρ X [da] ℓ.2.2 hc.2.1, RecordDatum.act_one_right laws hA]
    simp only [mul_one]
  -- the dual letter
  rw [MoritaLines.leftOf_append] at hc₁
  rcases hc₂ : M.leftOf [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩] c
    with _ | c₂
  · rw [hc₂] at hc₁
    exact absurd hc₁ (by simp)
  rw [T.mrow_typedVal_tensor ML hA hT ρ X (Expr.id [da]) ℓ.2.2 hc.2.1 1 1 _ _ evX rfl
    (fun x hx => hlines x (List.mem_append_right _ (List.mem_append_left _ hx)))
    (fun x hx => hlines x (List.mem_append_right _ (List.mem_append_right _ hx))) ev₂ c c₂ hc₂] at h₂
  generalize hP₂ : (⟨T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ * 1),
    M.pairRight (M.pairOfBasis r) ⟨0, hsize _⟩⟩ : Σ w : List (Fin R.letters), M.BasisIdx w) = P₂ at h₂
  obtain ⟨w₂, r₂⟩ := P₂
  have hw₂ : w₂ = T.word uX (leftLift T.σ (uX ++ [da]) ρ * 1) ++ T.word [da] (leftLift T.σ [da] ρ * 1) := by
    by_contra hw₂
    unfold MoritaLines.tensP at h₂
    simp only [hw₂, ↓reduceDIte] at h₂
    exact h₂ rfl
  subst hw₂
  obtain ⟨m', -, h₃⟩ := MultLines.tensP_ne_zero_pair c₂ _ _ r₂ _ q h₂
  have hdual := T.mrow_typedVal_id_support ML hA hT hR (leftLift T.σ [da] ρ * 1) ρ [da] (leftLift T.σ [da] ρ) rfl
    ℓ.2.2.2.2 hc.2.1.2.1 1 1 (by rw [mul_one, inv_mul_cancel]) [⟨da, j⟩] rfl rfl c _ ⟨c₂, m'⟩ q h₃
  have hdual' : (M.pairOfBasis r₂).2.1.1 = T.selWord readers hreaders [⟨da, j⟩] (leftLift T.σ [da] ρ) := by
    refine hdual.trans ?_
    rw [inv_one, T.moveSel_one readers hreaders]
    simp only [mul_one]
  refine ⟨(M.pairOfBasis r₂).1.1, ?_⟩
  have hr1 : r.1.1 = (M.pairOfBasis r).1.1 ++ (M.pairOfBasis r).2.1.1 :=
    (congrArg (fun p : M.BasisIdx (T.word [fa] (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ * 1) ++
      T.word (uX ++ [da]) (leftLift T.σ (uX ++ [da]) ρ * 1)) => p.1.1) (M.basisOfPair_pairOfBasis r)).symm
  have hr2 : (M.pairOfBasis r).2.1.1 = r₂.1.1 := by
    have := congrArg (fun P : Σ w : List (Fin R.letters), M.BasisIdx w => P.2.1.1) hP₂
    exact this
  have hr3 : r₂.1.1 = (M.pairOfBasis r₂).1.1 ++ (M.pairOfBasis r₂).2.1.1 :=
    (congrArg (fun p : M.BasisIdx (T.word uX (leftLift T.σ (uX ++ [da]) ρ * 1) ++
      T.word [da] (leftLift T.σ [da] ρ * 1)) => p.1.1) (M.basisOfPair_pairOfBasis r₂)).symm
  change r.1.1 = _
  rw [hr1, hr2, hr3]
  exact congrArg₂ (· ++ ·) hfar' (congrArg (_ ++ ·) hdual')

/-- **One letter of a word subdivision at the lifts** (Section 14; `T_c` is a unitary image of the column `t_b`
tensored with a nonzero map, and the update is linear on the whole column, so no nonzero row cancels): the probe row
of the gate of a letter followed by `I_(L') ⊗ X ⊗ I_(Lᵛ)`, at any input list, is nonzero exactly on the diagonal
`diag` and when the row of `X` at the list `1` at the forced block is nonzero, the left blocks of the dual line, of
the output of `X` and of the far line following each other. The gate enters through two facts on the
rows supported on its far slot
moved back by the top label of `X` and its dual slot: off the diagonal it kills them (`hkill`), on the diagonal it
kills
none of them but zero (`hinj`), the range condition of Section 14. -/
theorem mrow_letter_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {P uX wX : List (Fin n)} (fa da : Fin n)
    (gate : Expr S P ([fa] ++ (uX ++ [da]))) (X : Expr S uX wX)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))) ℓ)
    (i : Fin (readers fa)) (j : Fin (readers da)) (tX : TSel readers) (htX : tX.letters = wX)
    (hl : ∀ x ∈ T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ),
      M.isLine x.1)
    (ev : (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩]))
      (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)).letters =
        T.word ([fa] ++ (wX ++ [da])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ))
    (lin : H) (h : R.Perms) (s : H) (c : Fin M.blocks) (diag : Prop)
    (hkill : ¬ diag → ∀ G : M.PRow, (∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ),
        r⟩ o q ≠ 0 → ∃ σ : SelWord R, r.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders
          (Expr.top X ℓ.2.2.2.2.2.1)⁻¹ (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) [⟨fa, i⟩])
          (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
          (σ ++ T.selWord readers hreaders [⟨da, j⟩] (leftLift T.σ [da] ρ))) →
      M.compP (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ gate ℓ.2.1 h s)) G = 0)
    (hinj : diag → ∀ G : M.PRow, (∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ),
        r⟩ o q ≠ 0 → ∃ σ : SelWord R, r.1.1 = T.selWord readers hreaders (T.moveSel readers hreaders
          (Expr.top X ℓ.2.2.2.2.2.1)⁻¹ (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) [⟨fa, i⟩])
          (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ++
          (σ ++ T.selWord readers hreaders [⟨da, j⟩] (leftLift T.σ [da] ρ))) →
      M.compP (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ gate ℓ.2.1 h s)) G = 0 →
      ∀ r o q, G ⟨T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ), r⟩ o q = 0) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ
        (Expr.comp gate (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da])))) ℓ h s)
        (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)) ev c ≠ 0 ↔
      diag ∧ ∃ c₂ c₁ b, M.leftOf [⟨T.lo (leftLift T.σ [da] ρ) da, finCongr (hreaders (leftLift T.σ [da] ρ) da).symm j⟩]
          c = some c₂ ∧
        M.leftOf (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ))) c₂ = some c₁ ∧
        M.leftOf [⟨T.lo (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa,
          finCongr (hreaders (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ) fa).symm i⟩] c₁ = some b ∧
        ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ uX (leftLift T.σ [da] ρ)) (leftLift T.σ [da] ρ) X
          ℓ.2.2.2.2.2.1 1 1) (T.selWord readers hreaders tX (leftLift T.σ wX (leftLift T.σ [da] ρ)))
          (T.letters_selWord readers hreaders tX _ htX) c₂ ≠ 0 := by
  rw [T.mrow_typedVal_comp ML hA lin ρ gate _ ℓ hc h s _ ev c]
  have hsupp := fun (r : M.BasisIdx (T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)))
    (o q : M.UnitIdx) => T.mrow_outer_support ML hA hT hR ρ X fa da ℓ.2.2 hc.2.1 i j tX htX hl ev c ⟨_, r⟩ o q
  have hG := T.mrow_outer_ne_zero_iff ML hA hT ρ X fa da ℓ.2.2 hc.2.1 i j tX htX hl ev
    (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) 1 1 c
  constructor
  · intro hne
    have hGne : ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ) ρ
        (Expr.tensor (Expr.id [fa]) (Expr.tensor X (Expr.id [da]))) ℓ.2.2 1 1)
        (T.selWord readers hreaders ([⟨fa, i⟩] ++ (tX ++ [⟨da, j⟩])) (leftLift T.σ ([fa] ++ (wX ++ [da])) ρ)) ev c
          ≠ 0 :=
      fun h0 => hne (by rw [h0, M.compProgram_zero_right])
    by_cases hdg : diag
    · exact ⟨hdg, hG.mp hGne⟩
    · exact absurd (hkill hdg _ hsupp) hne
  · rintro ⟨hdg, hch⟩ h0
    apply hG.mpr hch
    funext p o q
    obtain ⟨w, p⟩ := p
    by_cases hw : w = T.word ([fa] ++ (uX ++ [da])) (leftLift T.σ ([fa] ++ (uX ++ [da])) ρ)
    · subst hw
      exact hinj hdg _ hsupp h0 p o q
    · exact ML.mrow_other _ _ ev c ⟨w, p⟩ hw o q

end Nodes

/-! ## The nested word subdivision at the lifts -/

section Strip

variable {R₀ : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H) {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {α π : Type} (far dualL : α → Fin R₀.letters) (nextPort : α → π → π) {portW : π → List (Fin R₀.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R₀.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))

/-- **The top label of a consistent nested subdivision at the lifts is that of its child**, when the gates have the top
label `1` (as `topLabel_nestStrip`). -/
theorem top_nestStrip (hA : TwistLaws R A act)
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R₀.letters)} (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ρ : H) (ℓ : Expr.Labels R.Perms readers (nestStrip far dualL nextPort gate W Q C)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (nestStrip far dualL nextPort gate W Q C)
        ℓ →
      Expr.top (nestStrip far dualL nextPort gate W Q C) ℓ = Expr.top C (nestCLabL far dualL nextPort gate W Q C ℓ)
  | [], _, _, _, _, _, _ => rfl
  | a :: W, Q, _, C, ρ, ℓ, hc => by
      change ℓ.1 = _
      rw [hc.2.2, htop ρ a Q ℓ.2.1 hc.1, RecordDatum.act_one_right laws hA, mul_one]
      exact (T.top_sandwich laws hA ρ [far a] [dualL a] _ ℓ.2.2 hc.2.1).trans
        (top_nestStrip hA htop W (nextPort a Q) C _ ℓ.2.2.2.2.2.1 hc.2.1.2.1.1)

/-- **(Section 14) on the nested word subdivision at the lifts**: the probe row of `nestStrip W Q C`
at any input list, at
the output selected word `fs ++ sC ++ ds.reverse` of line letters at the left lift of the output and the column `c`,
is nonzero exactly when the readings of the far and the dual letter agree on every letter (`diagL`, at the far slots
moved back by the top label `tC` of the child) and the probe row of the child at the list `1` and the forced block of
`c` (`forcedBlock` at the typed dual selections `dualSelL`) is nonzero; the child sits at the left lift `ρC` of the
reversed dual word. The gates have the top label `1`, the typed line letters are total, and at the letters of the word
with their ports (`GoodWord`, the pairs satisfying `good`) the gates satisfy the range condition on the diagonal and
kill the rows off it (`hB`, the rows read at the far slot `i` and the dual slot `j` of the output of the gate). -/
theorem mrow_nestStrip_ne_zero_iff_of_good (good : α → π → Prop) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (htop : ∀ ρ a Q ℓg, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      Expr.top (gate a Q) ℓg = 1)
    (htot : ∀ (l : H) (b : Fin R₀.letters), M.isLine (T.lo l b) → ∀ (i : Fin (R.readerCount (T.lo l b)))
      (c : Fin M.blocks), ∃ b', M.leftOf [⟨T.lo l b, i⟩] c = some b')
    {Y : List (Fin R₀.letters)} (tC : R.Perms)
    (diagL : (Σ a : Fin R₀.letters, Fin (readers a)) → (Σ a : Fin R₀.letters, Fin (readers a)) → Prop)
    (hB : ∀ (ρ : H) (a : α) (Q : π), good a Q → ∀ (ℓg : Expr.Labels R.Perms readers (gate a Q)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (gate a Q) ℓg →
      ∀ (lin : H) (h : R.Perms) (s : H) (i : Fin (readers (far a))) (j : Fin (readers (dualL a))),
      (diagL ⟨far a, i⟩ ⟨dualL a, j⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (portW (nextPort a Q) ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩]
            (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (portW (nextPort a Q) ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0 →
        ∀ r o q, G ⟨T.word ([far a] ++ (portW (nextPort a Q) ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ), r⟩ o q = 0) ∧
      (¬ diagL ⟨far a, i⟩ ⟨dualL a, j⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨T.word ([far a] ++ (portW (nextPort a Q) ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = T.selWord readers hreaders [⟨far a, i⟩]
            (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ) ++
            (σ ++ T.selWord readers hreaders [⟨dualL a, j⟩] (leftLift T.σ [dualL a] ρ))) →
        M.compP (T.word ([far a] ++ (portW (nextPort a Q) ++ [dualL a]))
          (leftLift T.σ ([far a] ++ (portW (nextPort a Q) ++ [dualL a])) ρ))
          (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ (gate a Q) ℓg h s)) G = 0)) :
    ∀ (W : List α) (Q : π), GoodWord nextPort good W Q →
      ∀ (C : Expr R₀.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms readers C), Expr.top C ℓC = tC →
      ∀ (ρ ρC : H), ρC = leftLift T.σ (W.map dualL).reverse ρ →
      ∀ (ℓ : Expr.Labels R.Perms readers (nestStrip far dualL nextPort gate W Q C)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (nestStrip far dualL nextPort gate W Q C)
        ℓ →
      nestCLabL far dualL nextPort gate W Q C ℓ = ℓC →
      ∀ (fs ds sC : TSel readers) (hfs : fs.letters = W.map far) (hds : ds.letters = W.map dualL)
        (hsC : sC.letters = Y),
      (∀ x ∈ T.selWord readers hreaders (stripSelL fs ds sC) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ),
        M.isLine x.1) →
      ∀ (lin : H) (h : R.Perms) (s : H) (c : Fin M.blocks),
      ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (nestStrip far dualL nextPort gate W Q C) ℓ h s)
          (T.selWord readers hreaders (stripSelL fs ds sC) (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ))
          (T.letters_selWord readers hreaders _ _ (letters_stripSelL far dualL nextPort W Q fs ds sC Y hfs hds hsC)) c
          ≠ 0 ↔
        (∀ x ∈ List.zip (T.moveSel readers hreaders tC⁻¹ (leftLift T.σ (stripOut far dualL nextPort W Q Y) ρ) fs) ds,
          diagL x.1 x.2) ∧
        ∃ b, forcedBlock M (T.dualSelL readers hreaders ds ρ) c = some b ∧
          ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (portW (innerPort nextPort W Q)) ρC) ρC C ℓC 1
            1)
            (T.selWord readers hreaders sC (leftLift T.σ Y ρC)) (T.letters_selWord readers hreaders sC _ hsC) b ≠ 0
  | [], Q, _, C, ℓC, _, ρ, ρC, hρC, ℓ, _, hℓ, [], [], sC, _, _, hsC, _, lin, h, s, c => by
      have hρ : ρC = ρ := by rw [hρC]; simp
      subst hρ hℓ
      rw [T.mrow_typedVal_ne_zero_iff ML hA lin (leftLift T.σ (portW (innerPort nextPort [] Q)) ρC) ρC _ ℓ h 1 s 1]
      constructor
      · intro hX
        exact ⟨fun x hx => absurd hx (by simp), c, rfl, hX⟩
      · rintro ⟨-, b, hb, hX⟩
        obtain rfl : c = b := Option.some.inj hb
        exact hX
  | [], _, _, _, _, _, _, _, _, _, _, _, _ :: _, _, _, hfs, _, _, _, _, _, _, _ => by simp at hfs
  | [], _, _, _, _, _, _, _, _, _, _, _, [], _ :: _, _, _, hds, _, _, _, _, _, _ => by simp at hds
  | _ :: _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, hfs, _, _, _, _, _, _, _ => by simp at hfs
  | _ :: _, _, _, _, _, _, _, _, _, _, _, _, _ :: _, [], _, _, hds, _, _, _, _, _, _ => by simp at hds
  | a :: W, Q, hgood, C, ℓC, htC, ρ, ρC, hρC, ℓ, hc, hℓ, ⟨fa, fi⟩ :: fs, ⟨da, di⟩ :: ds, sC, hfs, hds, hsC, hl, lin,
      h, s, c => by
      have hfs₀ := hfs
      have hds₀ := hds
      simp only [TSel.letters, List.map_cons, List.cons.injEq] at hfs₀ hds₀
      obtain ⟨hfa, hfs'⟩ := hfs₀
      obtain ⟨hda, hds'⟩ := hds₀
      subst hfa hda
      have hcN : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [dualL a] ρ)
          (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 := hc.2.1.2.1.1
      have hℓN : nestCLabL far dualL nextPort gate W (nextPort a Q) C ℓ.2.2.2.2.2.1 = ℓC := hℓ
      have htN : Expr.top (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 = tC :=
        (T.top_nestStrip far dualL nextPort gate hA htop W (nextPort a Q) C _ _ hcN).trans (by rw [hℓN]; exact htC)
      have hsN : (stripSelL fs ds sC).letters = stripOut far dualL nextPort W (nextPort a Q) Y :=
        letters_stripSelL far dualL nextPort W (nextPort a Q) fs ds sC Y hfs' hds' hsC
      have hl' : ∀ x ∈ T.selWord readers hreaders ([⟨far a, fi⟩] ++ (stripSelL fs ds sC ++ [⟨dualL a, di⟩]))
          (leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ), M.isLine x.1 :=
        hl
      have hlN : ∀ x ∈ T.selWord readers hreaders (stripSelL fs ds sC)
          (leftLift T.σ (stripOut far dualL nextPort W (nextPort a Q) Y) (leftLift T.σ [dualL a] ρ)), M.isLine x.1 := by
        intro x hx
        apply hl' x
        rw [T.selWord_outer_split readers hreaders ρ (far a) (dualL a) fi di _ hsN]
        exact List.mem_append_right _ (List.mem_append_left _ hx)
      have hlF : M.isLine (T.lo (leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++
          [dualL a])) ρ) (far a)) := by
        exact hl' ⟨T.lo (leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ)
          (far a), finCongr (hreaders (leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++
            [dualL a])) ρ) (far a)).symm fi⟩
          (by rw [T.selWord_outer_split readers hreaders ρ (far a) (dualL a) fi di _ hsN]
              exact List.mem_append_left _ (List.mem_singleton_self _))
      have hstep := T.mrow_letter_ne_zero_iff ML hA hT hR ρ (far a) (dualL a) (gate a Q)
        (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ hc fi di (stripSelL fs ds sC) hsN hl'
        (T.letters_selWord readers hreaders _ _ (letters_stripSelL far dualL nextPort (a :: W) Q _ _ sC Y hfs hds hsC))
        lin h s c
        (diagL ⟨far a, finCongr (hreaders (leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++
          [dualL a])) ρ) (far a)) (R.readerAct tC⁻¹ (T.lo (leftLift T.σ ([far a] ++
          (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ) (far a))
          (finCongr (hreaders (leftLift T.σ ([far a] ++
            (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ)
            (far a)).symm fi))⟩ ⟨dualL a, di⟩)
        (fun hn G hG => (hB ρ a Q hgood.1 ℓ.2.1 hc.1 lin h s _ di).2 hn G (by rw [htN] at hG; exact hG))
        (fun hy G hG => (hB ρ a Q hgood.1 ℓ.2.1 hc.1 lin h s _ di).1 hy G (by rw [htN] at hG; exact hG))
      refine hstep.trans ?_
      have IH := fun c₂ => mrow_nestStrip_ne_zero_iff_of_good good hA hT hR htop htot tC diagL hB W (nextPort a Q)
        hgood.2 C ℓC htC
        (leftLift T.σ [dualL a] ρ) ρC (hρC.trans (T.leftLift_dualRev_cons dualL a W ρ).symm) ℓ.2.2.2.2.2.1 hcN hℓN fs
        ds sC hfs' hds' hsC hlN (leftLift T.σ (portW (nextPort a Q)) (leftLift T.σ [dualL a] ρ)) 1 1 c₂
      have hmo : T.σ (far a) * leftLift T.σ ([far a] ++ (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ
          = leftLift T.σ (stripOut far dualL nextPort W (nextPort a Q) Y) (leftLift T.σ [dualL a] ρ) := by
        have e := wordPerm_mul_leftLift_append T.σ [far a]
          (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a]) ρ
        rw [wordPerm_cons, wordPerm_nil, one_mul] at e
        rw [e, leftLift_append]
      change _ ↔ (∀ x ∈ List.zip (T.moveSel readers hreaders tC⁻¹ (leftLift T.σ ([far a] ++
          (stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a])) ρ) (⟨far a, fi⟩ :: fs)) (⟨dualL a, di⟩ :: ds),
          diagL x.1 x.2) ∧ ∃ b, ((M.leftOf [⟨T.lo (leftLift T.σ [dualL a] ρ) (dualL a),
            finCongr (hreaders (leftLift T.σ [dualL a] ρ) (dualL a)).symm di⟩] c).bind
            (forcedBlock M (T.dualSelL readers hreaders ds (leftLift T.σ [dualL a] ρ)))) = some b ∧ _
      rw [T.moveSel_cons readers hreaders, hmo]
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hdg, c₂, c₁, b, h₂, -, -, hX⟩
        obtain ⟨hall, b', hb', hC⟩ := (IH c₂).mp hX
        exact ⟨⟨hdg, hall⟩, b', by rw [h₂]; exact hb', hC⟩
      · rintro ⟨⟨hdg, hall⟩, b', hb', hC⟩
        rcases h₂ : M.leftOf [⟨T.lo (leftLift T.σ [dualL a] ρ) (dualL a),
            finCongr (hreaders (leftLift T.σ [dualL a] ρ) (dualL a)).symm di⟩] c with _ | c₂
        · rw [h₂] at hb'
          exact absurd hb' (by simp)
        · rw [h₂, Option.bind_some] at hb'
          have hX := (IH c₂).mpr ⟨hall, b', hb', hC⟩
          rcases h₁ : M.leftOf (T.selWord readers hreaders (stripSelL fs ds sC)
              (leftLift T.σ (stripOut far dualL nextPort W (nextPort a Q) Y) (leftLift T.σ [dualL a] ρ))) c₂ with _ | c₁
          · exact absurd (ML.mrow_eq_zero_of_leftOf _ _ _ c₂ h₁) hX
          · obtain ⟨b, hb⟩ := htot _ (far a) hlF _ c₁
            exact ⟨hdg, c₂, c₁, b, rfl, h₁, hb, hX⟩

end Strip

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
