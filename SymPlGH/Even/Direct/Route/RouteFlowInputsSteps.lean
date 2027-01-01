module

public import SymPlGH.Evaluation.Odd.Record.LiftedFlowInputs
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandNodes
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Even.Direct.Compile.CompileNodes

/-!
# The condition at the transports at the lifts along the steps of the elimination

For Lemma 14.34: the decorated input words of the transports, and the access to the word program, by which the
forward replay keeps the origin and the transported position of every surviving old letter; read in the labelled frame
of Lemma 14.24. The condition `FlowInputsL` reads the given words only at the
offsets of the word nodes of the expression (`flowInputsL_iff`); it holds on every expression without tables, the
identity of a row included (`flowInputsL_idRow`); on an input-less expression it passes to the expression rotated by a
port, read at the left lift of the port with the words two keys on (`flowInputsL_rot`), to the expression capped at
its first two ports (`flowInputsL_capNode`), and to a tensor product of input-less arms, the first read at the left lift
of the output of the second (`flowInputsL_tensor_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter dualLetter idRow rotateExpr capNode
  portAt)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ)

/-- **The condition at the transports reads the words only at the offsets of the word nodes**: two families of
words agreeing at the word nodes from two offsets give the same condition. -/
theorem flowInputsL_iff (inp inp' : ℕ → TSel R₀.readerCount) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (off off' : ℕ) (σ : TSel R₀.readerCount),
      (∀ j, j < nWord c → inp (off + j) = inp' (off' + j)) →
      (T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t off σ ↔
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp' ρ c y t off' σ)
  | ρ, .comp f g, y, t, off, off', σ, he => by
      unfold FlowInputsL
      split_ifs
      · exact Iff.rfl
      · rw [flowInputsL_iff inp inp' ρ f _ _ off off' σ (fun j hj => he j (by simp only [nWord]; omega)),
          flowInputsL_iff inp inp' ρ g _ _ (off + nWord f) (off' + nWord f) _ (fun j hj => by
            rw [Nat.add_assoc, Nat.add_assoc]; exact he _ (by simp only [nWord]; omega))]
  | ρ, .tensor f g, y, t, off, off', σ, he => by
      unfold FlowInputsL
      rw [flowInputsL_iff inp inp' _ f _ _ off off' _ (fun j hj => he j (by simp only [nWord]; omega)),
        flowInputsL_iff inp inp' ρ g _ _ (off + nWord f) (off' + nWord f) _ (fun j hj => by
          rw [Nat.add_assoc, Nat.add_assoc]; exact he _ (by simp only [nWord]; omega))]
  | _, .table l s t', y, t, off, off', σ, he => by
      have h0 := he 0 (by simp [nWord])
      simp only [Nat.add_zero] at h0
      unfold FlowInputsL
      rw [h0]
  | _, .occ _, _, _, _, _, _, _ => Iff.rfl
  | _, .read _, _, _, _, _, _, _ => Iff.rfl
  | _, .identity _, _, _, _, _, _, _ => Iff.rfl
  | _, .cup _, _, _, _, _, _, _ => Iff.rfl
  | _, .cap _, _, _, _, _, _, _ => Iff.rfl
  | _, .select _, _, _, _, _, _, _ => Iff.rfl

/-- **The identity of a row has no transports.** -/
theorem flowInputsL_idRow (inp : ℕ → TSel R₀.readerCount) (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (row : List (ℕ × Bool)) (ρ : H) (y t : List (Fin d)) (off : ℕ) (σ : TSel R₀.readerCount),
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
        (idRow e0 addr row) y t off σ
  | [], _, _, _, _, _ => trivial
  | _ :: row, ρ, _, _, _, _ => ⟨trivial, flowInputsL_idRow inp e0 addr row ρ _ _ _ _⟩

/-- **A tensor product of input-less arms meets the condition at the transports** when its arms do, the first at the
left lift of the output of the second. -/
theorem flowInputsL_tensor_nil (inp : ℕ → TSel R₀.readerCount) (ρ : H) (f g : CExpr R₀.signature)
    (y t : List (Fin d)) (off : ℕ) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ (.tensor f g) y t
        off [] ↔
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp
          (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) off [] ∧
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ g
          (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (off + nWord f) [] := by
  simp only [FlowInputsL, List.take_nil, List.drop_nil]
  rfl

/-- **The cap at the first two ports of an expression meets the condition at the transports** when the expression
does on its part of the tuples. -/
theorem flowInputsL_capNode (inp : ℕ → TSel R₀.readerCount) (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool)
    (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) (y t : List (Fin d)) (off : ℕ)
    (σ : TSel R₀.readerCount)
    (h : T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c
      (y.take (nVars c)) (t.take (nTurns X ws letterCup c)) off σ) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
      (capNode e0 addr p' row c) y t off σ := by
  unfold capNode FlowInputsL
  split_ifs
  exact ⟨h, trivial, flowInputsL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
      inp e0 addr row ρ _ _ _ _⟩

/-- **The rotation of an input-less expression by a port meets the condition at the transports** when the expression
does at the left lift of the port, on its part of the tuples, with the words two keys on (the keys of the read cup and
of the identity of the flipped port come first). -/
theorem flowInputsL_rot (inp : ℕ → TSel R₀.readerCount) (e0 : ℕ) (addr : ℕ → ℕ) (w : ℕ × Bool)
    (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) (y t : List (Fin d)) (hin : inLen ws c = 0)
    (h : T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel (fun j => inp (j + 2))
      (permLift (outP (.identity w)) ρ) c (y.take (nVars c))
      ((t.drop (nTurns X ws letterCup (.cup (w.1, !w.2)))).take (nTurns X ws letterCup c)) 0 []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ
      (rotateExpr w c (idRow e0 addr row)) y t 0 [] := by
  unfold rotateExpr
  simp only [FlowInputsL, occReadNode, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
  refine ⟨?_, flowInputsL_idRow T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
      inp e0 addr row _ _ _ _ _⟩
  have hl : ∀ σ : TSel R₀.readerCount, σ.length ≤ inLen ws (CExpr.identity (S := R₀.signature) (w.1, !w.2)) →
      σ.drop (inLen ws (CExpr.identity (S := R₀.signature) (w.1, !w.2))) = [] := fun σ hσ =>
    List.drop_eq_nil_of_le hσ
  rw [hl _ (by rw [length_moveSel, List.length_take]; simp only [inLen, hin, Nat.add_zero]; omega)]
  refine (flowInputsL_iff T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp
    (fun j => inp (j + 2)) _ c _ _ _ 0 [] (fun j _ => by
      show inp _ = inp _
      congr 1
      simp only [nWord]
      omega)).mpr ?_
  simp only [nVars_comp, nVars_tensor, nVars_cup, nVars_identity, nTurns_comp, nTurns_tensor, nTurns_identity,
    List.drop_zero, List.take_take, zero_add, add_zero, List.drop_take] at h ⊢
  convert h using 3
  all_goals omega
