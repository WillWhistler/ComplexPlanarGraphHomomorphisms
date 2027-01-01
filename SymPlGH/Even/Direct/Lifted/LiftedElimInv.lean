module

public import SymPlGH.Even.Direct.Replay.ReplayOracleInv
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandNodes

/-!
# The invariant of the instrumented elimination at the lifts

Lemmas 14.23, 14.34 and 14.37, read in the labelled frame. The expression of a state is over the
untyped datum `R₀` and is read at a
right lift; every word node is read at its right lift in the recursion of the lifts of Lemma 14.34 (a tensor product
reads its first arm at the left lift of the output of the second, `wordLiftAtL`), its oracle value read by the reader
`wv` of that lift (`nodeOL`). The ports of a row are read from their left lifts, the last port of
the row ending at the right lift of the
state (`rowDenL`). A state is in order at the lifts (`ElimStateOKL`) when, besides the shape of its runs, keys and
carried positions and the output of its expression being the word of its row (`outP`), at its right lift `ρ` (the
lift of the state in the elimination, where its ports are typed) the oracle fits, and at every admissible value of
the leaves and frames, every reading of its variables (`Rd`) and every value of its frames at which its carried
positions hold (`Cr`), the turn tuple is compatible at that lift (`StrandCompatibleCL`) and the carried positions at
its ports (`flowCL`) are those of the decorated words of its runs read from the lifts of the ports. The tensor product
keeps the invariant (`stateOK_tensorWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The readers of the word nodes at the lifts -/

section LiftsAtL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {Λ : Type} (outP : CExpr S → H)
  (wl : H → CExpr S → Λ)

/-- **The datum of the word node at a key of an expression read at a right lift**: the keys of the second arm of a
composite or tensor product come after the word nodes of the first; a composite reads both arms at its right lift, a
tensor product its first arm at the left lift of the output of the second (Lemma 14.34). -/
def wordLiftAtL : H → CExpr S → ℕ → Λ
  | ρ, .comp f g, k => if k < wordCount f then wordLiftAtL ρ f k else wordLiftAtL ρ g (k - wordCount f)
  | ρ, .tensor f g, k =>
      if k < wordCount f then wordLiftAtL (permLift (outP g) ρ) f k else wordLiftAtL ρ g (k - wordCount f)
  | ρ, .table l s t, _ => wl ρ (.table l s t)
  | ρ, .identity q, _ => wl ρ (.identity q)
  | ρ, .cup q, _ => wl ρ (.cup q)
  | ρ, .cap q, _ => wl ρ (.cap q)
  | ρ, .occ k, _ => wl ρ (.occ k)
  | ρ, .read a, _ => wl ρ (.read a)
  | ρ, .select ls, _ => wl ρ (.select ls)

/-- A property of the data of all word nodes at all lifts holds at every key. -/
theorem wordLiftAtL_forall {Q : Λ → Prop} (h : ∀ ρ J, Q (wl ρ J)) :
    ∀ (ρ : H) (c : CExpr S) (k : ℕ), Q (wordLiftAtL outP wl ρ c k)
  | ρ, .comp f g, k => by
      unfold wordLiftAtL
      split_ifs
      · exact wordLiftAtL_forall h ρ f k
      · exact wordLiftAtL_forall h ρ g _
  | ρ, .tensor f g, k => by
      unfold wordLiftAtL
      split_ifs
      · exact wordLiftAtL_forall h _ f k
      · exact wordLiftAtL_forall h ρ g _
  | _, .table _ _ _, _ => h _ _
  | _, .identity _, _ => h _ _
  | _, .cup _, _ => h _ _
  | _, .cap _, _ => h _ _
  | _, .occ _, _ => h _ _
  | _, .read _, _ => h _ _
  | _, .select _, _ => h _ _

/-- The word lift of a composite at a left word is that of the left factor. -/
theorem wordLiftAtL_comp_lt (ρ : H) (f g : CExpr S) {k : ℕ} (hk : k < wordCount f) :
    wordLiftAtL outP wl ρ (.comp f g) k = wordLiftAtL outP wl ρ f k := by
  simp only [wordLiftAtL, hk, ↓reduceIte]

/-- The word lift of a composite at a right word is that of the right factor. -/
theorem wordLiftAtL_comp_ge (ρ : H) (f g : CExpr S) {k : ℕ} (hk : wordCount f ≤ k) :
    wordLiftAtL outP wl ρ (.comp f g) k = wordLiftAtL outP wl ρ g (k - wordCount f) := by
  simp only [wordLiftAtL, show ¬ k < wordCount f by omega, ↓reduceIte]

/-- The word lift of a tensor at a left word is that of the left factor with the lift of the right. -/
theorem wordLiftAtL_tensor_lt (ρ : H) (f g : CExpr S) {k : ℕ} (hk : k < wordCount f) :
    wordLiftAtL outP wl ρ (.tensor f g) k = wordLiftAtL outP wl (permLift (outP g) ρ) f k := by
  simp only [wordLiftAtL, hk, ↓reduceIte]

/-- The word lift of a tensor at a right word is that of the right factor. -/
theorem wordLiftAtL_tensor_ge (ρ : H) (f g : CExpr S) {k : ℕ} (hk : wordCount f ≤ k) :
    wordLiftAtL outP wl ρ (.tensor f g) k = wordLiftAtL outP wl ρ g (k - wordCount f) := by
  simp only [wordLiftAtL, show ¬ k < wordCount f by omega, ↓reduceIte]

/-- The word lift of a tensor at a shifted right word is that of the right factor. -/
theorem wordLiftAtL_tensor_add (ρ : H) (f g : CExpr S) (j : ℕ) :
    wordLiftAtL outP wl ρ (.tensor f g) (j + wordCount f) = wordLiftAtL outP wl ρ g j := by
  rw [wordLiftAtL_tensor_ge outP wl ρ f g (Nat.le_add_left _ _), Nat.add_sub_cancel]

end LiftsAtL

/-! ## The fit of an oracle at the lifts -/

section FitsL

variable {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (outP : CExpr S → H)
  (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (Q : H → CExpr S → A.Sel → Prop)

/-- **The oracle fits a node read at a right lift** (as `OracleFits`): at every word node the value at its offset has
as many letters as the node has turn slots and satisfies `Q` at the right lift of the word node, a tensor product
reading its first arm at the left lift of the output of the second. -/
def OracleFitsL : H → CExpr S → ℕ → Prop
  | ρ, .comp f g, off => OracleFitsL ρ f off ∧ OracleFitsL ρ g (off + nWord f)
  | ρ, .tensor f g, off => OracleFitsL (permLift (outP g) ρ) f off ∧ OracleFitsL ρ g (off + nWord f)
  | ρ, .table l s t, off => (A.den (O off)).length = (wp (.table l s t)).length ∧ Q ρ (.table l s t) (O off)
  | ρ, .identity q, off => (A.den (O off)).length = (wp (.identity q)).length ∧ Q ρ (.identity q) (O off)
  | ρ, .cup q, off => (A.den (O off)).length = (wp (.cup q)).length ∧ Q ρ (.cup q) (O off)
  | ρ, .cap q, off => (A.den (O off)).length = (wp (.cap q)).length ∧ Q ρ (.cap q) (O off)
  | _, _, _ => True

end FitsL

/-! ## The oracle and the rows at the lifts -/

section ReadingL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H)

/-- **The oracle of an instrumented state read at a right lift**: the value at every key read by the reader `wv` of
the right lift of its word node. -/
def nodeOL (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ρ : H) (leaf fr : ℕ → mr.M)
    (x : NodeWG R₀.signature R₀) (k : ℕ) : SelWord RT :=
  wordLiftAtL outP wv ρ x.1 k (nodeO leaf fr x k)

variable (addr : ℕ → ℕ)

/-- The permutation of the word of a port: that of the output of its identity. -/
def portPermL (q : ℕ × Bool) : H := outP (.identity (portAt addr q))

/-- **The permutation of the word of a row** (the word of a row is the concatenation of the words of its ports). -/
def rowPermL : List (ℕ × Bool) → H
  | [] => 1
  | q :: row => rowPermL row * portPermL outP addr q

/-- **The decorated word of a row read at a right lift**: the runs of every port under their members, read by the
reading of the left lift `pl λ q` of the port whose right end is at `λ`, the last port ending at the right lift. -/
def rowDenL (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (ρ : H) :
    List (ℕ × Bool) → List (List AccTerm) → (AccTerm → mr.M) → SelWord RT
  | q :: row, ms :: mss, ev =>
      mr.den P (pl (permLift (rowPermL outP addr row) ρ) q) ((runSel segs q ms).map ev) ++
        rowDenL pl segs ρ row mss ev
  | _, _, _ => []

end ReadingL

/-! ## The invariant at the lifts -/

section InvariantL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The letters of the oracle value of a word node read at a right lift**: a read cup reads the typed letters of its
output from its left lift, a read cap whose expansion reads slots the typed letters of its input from its left lift
(the condition `TurnLetters` at the lifts). -/
def TurnLettersL (ρ : H) : CExpr R₀.signature → SelWord RT → Prop
  | .cup q, σt => SelWord.letters σt =
      T.word ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) (permLift (outP (.cup q)) ρ)
  | .cap q, σt => turnCoords X letterCup ws (.cap q) ≠ [] → SelWord.letters σt =
      T.word ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) (permLift (inProgram (.cap q)) ρ)
  | _, _ => True

/-- **The oracle of an instrumented state fits at its right lift `ρ`**: one list of runs per port, distinct keys, and
the oracle read at the lifts of its word nodes fitting (`OracleFitsL`) at every admissible value of the leaves and of
the frames. -/
def ElimFitOKL (ρ : H) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ KeysOK x ∧
    ∀ (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x)
        (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0

/-- **An instrumented state is in order at its right lift `ρ`** (Lemmas 14.23, 14.34 and 14.37, read at the lifts): one
list of runs per port, distinct keys, carried positions on its variables, the output of its expression the word of its
row, the oracle fitting at `ρ`, and at every admissible value of the leaves and of the frames, every reading of its
variables (`Rd`) and every value of its frames at which its carried positions hold (`Cr`), all at `ρ`: the turn tuple is
compatible at `ρ`, and the carried positions at the ports are those of the decorated words of the runs read from the
lifts of the ports. -/
def ElimStateOKL (ρ : H) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ KeysOK x ∧ (∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) ∧
  outP x.1 = rowPermL outP addr row ∧
  (∀ (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x)
      (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0) ∧
  ∀ (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
    (∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y
        (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) [] ∧
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) []).length =
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).length ∧
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) []) =
        RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr))

end InvariantL

end SymPlGH.Record.Direct
