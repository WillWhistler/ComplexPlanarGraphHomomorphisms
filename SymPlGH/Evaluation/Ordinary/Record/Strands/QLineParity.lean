module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SlotParTotal
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The parity of the bits of a block from its parity law and the parities of its lines

See Lemmas 17.16 and 17.27 (type Q: the matrix units are even, and every generated map is even; at a fixed label the
difference of the parity from the fibre parity is a fixed bit).

When the parity of the coordinates is the parity of the carriers of the bits plus a correction on the lines, a block
commuting with the parity operators of its words (`hcomm`) whose nonzero entries carry one total correction `off`
(`hoff`) is homogeneous of degree `off` for the parity of the carriers (`homog_of_comm_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Split

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  (Γ Γc γ : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2)

/-- The parity of a tuple for a sum of parities is the sum of the parities. -/
theorem wordPar_add (hs : ∀ x t, Γ x t = Γc x t + γ x t) :
    ∀ (w : List (Fin n)) (o : WordIdx (pdim Φ σ) w), wordPar Γ w o = wordPar Γc w o + wordPar γ w o
  | [], _ => by simp [wordPar]
  | x :: w, o => by
    simp only [wordPar, hs, wordPar_add hs w o.2]
    ring

/-- **A block commuting with the parity operators of its words is homogeneous for the parity of the carriers** of the
degree of the total correction of its nonzero entries, when the parity is that of the carriers plus the correction
(`hs`). -/
theorem homog_of_comm_split (hs : ∀ x t, Γ x t = Γc x t + γ x t) {wo wi : List (Fin n)}
    (X : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hcomm : posOp wo (gradFam Γ) * X = X * posOp wi (gradFam Γ)) (off : ZMod 2)
    (hoff : ∀ o i, X o i ≠ 0 → wordPar γ wo o + wordPar γ wi i = off) :
    posOp wo (gradFam Γc) * X * posOp wi (gradFam Γc) = sgn off • X := by
  ext o i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.mul_apply, Finset.sum_eq_single o]
  · rw [posOp_gradingOp_apply, posOp_gradingOp_apply, ite_eq_left rfl, ite_eq_left rfl, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hne : X o i = 0
    · rw [hne]; ring
    have e1 := wordPar_eq_of_comm Γ X hcomm hne
    rw [wordPar_add Γ Γc γ hs, wordPar_add Γ Γc γ hs] at e1
    have e2 : wordPar Γc wo o + wordPar Γc wi i = off := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← hoff o i hne]
      linear_combination e1 + (wordPar Γc wi i - wordPar γ wo o) * h2
    have e3 : sgn (wordPar Γc wo o) * sgn (wordPar Γc wi i) = sgn off := by
      rw [← SymPlGH.Algebra.Super.sgn_add, e2]
    rw [← e3]
    ring
  · intro y _ hy
    rw [posOp_gradingOp_apply, ite_eq_right (Ne.symm hy), zero_mul]
  · simp
  · intro y _ hy
    rw [posOp_gradingOp_apply, ite_eq_right hy, mul_zero]
  · simp

end Split

/-! ## The parities of the lines on the tuples fitting label paths -/

section Lines

variable {n : ℕ} {J₀ : Type} (lst : Fin n → Option (Equiv.Perm J₀)) (gl : Fin n → J₀ → ZMod 2)

/-- **The parity of the lines along labels**: the parity of each letter at its left label. -/
def linePar : List (Fin n) → (ℕ → J₀) → ZMod 2
  | [], _ => 0
  | x :: w, g => gl x (g 0) + linePar w (fun i => g (i + 1))

/-- The line parity depends only on the labels along the word. -/
theorem linePar_congr : ∀ (w : List (Fin n)) (g g' : ℕ → J₀), (∀ i < w.length, g i = g' i) →
    linePar gl w g = linePar gl w g'
  | [], _, _, _ => rfl
  | x :: w, g, g', h => by
    simp only [linePar]
    rw [h 0 (by simp), linePar_congr w _ _ fun i hi => h (i + 1) (by simp; omega)]

/-- The line parity of a concatenation is the sum. -/
theorem linePar_append : ∀ (a b : List (Fin n)) (g : ℕ → J₀),
    linePar gl (a ++ b) g = linePar gl a g + linePar gl b (fun i => g (a.length + i))
  | [], b, g => by simp [linePar]
  | x :: a, b, g => by
    simp only [List.cons_append, linePar, linePar_append a b]
    rw [add_assoc]
    congr 2
    exact linePar_congr gl b _ _ fun i _ => congrArg g (by simp; omega)

/-- Words without lines have zero line parity. -/
theorem linePar_none (hgl0 : ∀ x, lst x = none → gl x = fun _ => 0) :
    ∀ (m : List (Fin n)) (g : ℕ → J₀), (∀ x ∈ m, lst x = none) → linePar gl m g = 0
  | [], _, _ => rfl
  | x :: m, g, h => by
    simp only [linePar]
    rw [hgl0 x (h x (by simp)), linePar_none hgl0 m _ fun y hy => h y (by simp [hy]), add_zero]

/-- The step condition of a concatenation implies that of its second part. -/
theorem stepsOK_append_right : ∀ (l₁ l₂ : List (Option (Equiv.Perm J₀))) (g : ℕ → J₀),
    StepsOK (l₁ ++ l₂) g → StepsOK l₂ (fun i => g (l₁.length + i))
  | [], l₂, g, h => by simpa using h
  | c :: l₁, l₂, g, h => by
    have h' := stepsOK_append_right l₁ l₂ _ h.2
    refine (stepsOK_congr l₂ _ _ fun i _ => ?_).mp h'
    exact congrArg g (by simp; omega)

/-- The step condition of a concatenation implies that of its first part. -/
theorem stepsOK_append_left : ∀ (l₁ l₂ : List (Option (Equiv.Perm J₀))) (g : ℕ → J₀),
    StepsOK (l₁ ++ l₂) g → StepsOK l₁ g
  | [], _, _, _ => trivial
  | _ :: l₁, l₂, _, h => ⟨h.1, stepsOK_append_left l₁ l₂ _ h.2⟩

/-- **Prescribed steps from a common start agree.** -/
theorem steps_prefix_eq : ∀ (a : List (Fin n)) (g g' : ℕ → J₀), StepsOK (a.map lst) g → StepsOK (a.map lst) g' →
    (∀ x ∈ a, (lst x).isSome) → g 0 = g' 0 → ∀ m ≤ a.length, g m = g' m
  | [], _, _, _, _, _, h0, m, hm => by
    obtain rfl : m = 0 := by simpa using hm
    exact h0
  | x :: a, g, g', hs, hs', ha, h0, m, hm => by
    obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.mp (ha x (by simp))
    have h1 : g 1 = g' 1 := by
      rw [hs.1 π (by simp [hπ]), hs'.1 π (by simp [hπ]), h0]
    rcases m with _ | m
    · exact h0
    · exact steps_prefix_eq a (fun i => g (i + 1)) (fun i => g' (i + 1)) hs.2 hs'.2
        (fun y hy => ha y (by simp [hy])) h1 m (by simpa using hm)

/-- **Prescribed steps to a common end agree.** -/
theorem steps_suffix_eq : ∀ (b : List (Fin n)) (g g' : ℕ → J₀), StepsOK (b.map lst) g → StepsOK (b.map lst) g' →
    (∀ x ∈ b, (lst x).isSome) → g b.length = g' b.length → ∀ m ≤ b.length, g m = g' m
  | [], _, _, _, _, _, hl, m, hm => by
    obtain rfl : m = 0 := by simpa using hm
    exact hl
  | x :: b, g, g', hs, hs', hb, hl, m, hm => by
    obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.mp (hb x (by simp))
    have ih := steps_suffix_eq b (fun i => g (i + 1)) (fun i => g' (i + 1)) hs.2 hs'.2
      (fun y hy => hb y (by simp [hy])) (by simpa using hl)
    rcases m with _ | m
    · have h1 := ih 0 (Nat.zero_le _)
      rw [hs.1 π (by simp [hπ]), hs'.1 π (by simp [hπ])] at h1
      exact smul_left_cancel π h1
    · exact ih m (by simpa using hm)

/-- **A word of lines, letters without lines and lines.** -/
def LineSplit (w : List (Fin n)) : Prop :=
  ∃ a m b : List (Fin n), w = a ++ m ++ b ∧ (∀ x ∈ a, (lst x).isSome) ∧ (∀ x ∈ m, lst x = none) ∧
    ∀ x ∈ b, (lst x).isSome

/-- **On a word of lines, letters without lines and lines the parity of the lines along prescribed steps is fixed by
the end labels.** -/
theorem linePar_eq_of_split (hgl0 : ∀ x, lst x = none → gl x = fun _ => 0) {w : List (Fin n)} (hw : LineSplit lst w)
    (g g' : ℕ → J₀) (hs : StepsOK (w.map lst) g) (hs' : StepsOK (w.map lst) g') (h0 : g 0 = g' 0)
    (hl : g w.length = g' w.length) : linePar gl w g = linePar gl w g' := by
  obtain ⟨a, m, b, rfl, ha, hm, hb⟩ := hw
  have split : ∀ G : ℕ → J₀, linePar gl (a ++ m ++ b) G =
      linePar gl a G + linePar gl m (fun i => G (a.length + i)) + linePar gl b (fun i => G ((a ++ m).length + i)) :=
    fun G => by rw [linePar_append, linePar_append]
  rw [split g, split g', linePar_none lst gl hgl0 m _ hm, linePar_none lst gl hgl0 m _ hm]
  simp only [List.map_append, List.append_assoc] at hs hs'
  have hpa := steps_prefix_eq lst a g g' (stepsOK_append_left _ _ _ hs) (stepsOK_append_left _ _ _ hs') ha h0
  have hsb := stepsOK_append_right (m.map lst) (b.map lst) _ (stepsOK_append_right (a.map lst) _ _ hs)
  have hsb' := stepsOK_append_right (m.map lst) (b.map lst) _ (stepsOK_append_right (a.map lst) _ _ hs')
  have hpb := steps_suffix_eq lst b _ _ hsb hsb' hb (by
    simp only [List.length_map]
    have e : a.length + (m.length + b.length) = (a ++ m ++ b).length := by simp only [List.length_append]; omega
    rw [e]
    exact hl)
  have ea : linePar gl a g = linePar gl a g' := linePar_congr gl a _ _ fun i hi => hpa i hi.le
  have eb : linePar gl b (fun i => g ((a ++ m).length + i)) = linePar gl b (fun i => g' ((a ++ m).length + i)) := by
    refine linePar_congr gl b _ _ fun i hi => ?_
    have := hpb i hi.le
    simp only [List.length_map] at this
    simpa [List.length_append, Nat.add_assoc] using this
  rw [ea, eb]

open Classical in
/-- **The parity of the lines of a word between two labels**: along any prescribed steps from the first to the second,
`0` if there is none. -/
def lineOffW (w : List (Fin n)) (b d : J₀) : ZMod 2 :=
  if h : ∃ g : ℕ → J₀, StepsOK (w.map lst) g ∧ g 0 = b ∧ g w.length = d then linePar gl w h.choose else 0

/-- The line parity is the line offset sum. -/
theorem linePar_eq_lineOffW (hgl0 : ∀ x, lst x = none → gl x = fun _ => 0) {w : List (Fin n)}
    (hw : LineSplit lst w) (g : ℕ → J₀) (hs : StepsOK (w.map lst) g) :
    linePar gl w g = lineOffW lst gl w (g 0) (g w.length) := by
  classical
  have h : ∃ g' : ℕ → J₀, StepsOK (w.map lst) g' ∧ g' 0 = g 0 ∧ g' w.length = g w.length := ⟨g, hs, rfl, rfl⟩
  unfold lineOffW
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact linePar_eq_of_split lst gl hgl0 hw g _ hs h.choose_spec.1 h.choose_spec.2.1.symm h.choose_spec.2.2.symm

/-- The empty word splits into lines. -/
theorem lineSplit_nil : LineSplit lst [] := ⟨[], [], [], rfl, by simp, by simp, by simp⟩

/-- A one-letter word splits into lines. -/
theorem lineSplit_one (x : Fin n) : LineSplit lst [x] := by
  cases h : lst x
  · exact ⟨[], [x], [], rfl, by simp, by simp [h], by simp⟩
  · exact ⟨[x], [], [], rfl, by simp [h], by simp, by simp⟩

/-- A two-letter word splits into lines. -/
theorem lineSplit_two (x y : Fin n) : LineSplit lst [x, y] := by
  cases hx : lst x <;> cases hy : lst y
  · exact ⟨[], [x, y], [], rfl, by simp, by simp [hx, hy], by simp⟩
  · exact ⟨[], [x], [y], rfl, by simp, by simp [hx], by simp [hy]⟩
  · exact ⟨[x], [y], [], rfl, by simp [hx], by simp [hy], by simp⟩
  · exact ⟨[x, y], [], [], rfl, by simp [hx, hy], by simp, by simp⟩

/-- **A word of at most two letters splits into lines, other letters and lines.** -/
theorem lineSplit_of_length_le_two : ∀ w : List (Fin n), w.length ≤ 2 → LineSplit lst w
  | [], _ => lineSplit_nil lst
  | [x], _ => lineSplit_one lst x
  | [x, y], _ => lineSplit_two lst x y
  | _ :: _ :: _ :: _, h => absurd h (by simp)

/-- Lines followed by a letter without line split. -/
theorem lineSplit_lines_append (a : List (Fin n)) (ha : ∀ x ∈ a, (lst x).isSome) (y : Fin n) (hy : lst y = none) :
    LineSplit lst (a ++ [y]) := ⟨a, [y], [], by simp, ha, by simp [hy], by simp⟩

end Lines

section Fit

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (lst : Fin n → Option (Equiv.Perm J₀)) (gl : Fin n → J₀ → ZMod 2) (γ : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2)

/-- **The parity of a tuple fitting a path is the parity of the lines along its labels**, when the parity of a
coordinate is the parity of its letter at its left label. -/
theorem wordPar_eq_linePar (hγ : ∀ x t, γ x t = gl x (coordLabels Φ σ x t).1) :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (o : WordIdx (pdim Φ σ) w), LabelsFit Φ σ w p o →
      wordPar γ w o = linePar gl w (lab p)
  | [], _, _, _ => rfl
  | x :: w, p, o, hf => by
    simp only [wordPar, linePar]
    rw [hγ, hf.1, lab_zero, wordPar_eq_linePar hγ w _ o.2 hf.2]
    exact congrArg _ (linePar_congr gl w _ _ fun i hi => lab_succ p i hi.le)

/-- **A tuple fitting a path steps its labels at the lines**, when every coordinate of a line steps its labels. -/
theorem stepsOK_of_fit (hl : ∀ x t (π : Equiv.Perm J₀), lst x = some π →
      (coordLabels Φ σ x t).2 = π (coordLabels Φ σ x t).1) :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (o : WordIdx (pdim Φ σ) w), LabelsFit Φ σ w p o →
      StepsOK (w.map lst) (lab p)
  | [], _, _, _ => trivial
  | x :: w, p, o, hf => by
    refine ⟨fun π hπ => ?_, ?_⟩
    · have e := hl x o.1 π hπ
      rw [hf.1] at e
      rw [← lab_succ p 0 (Nat.zero_le _), lab_zero, lab_zero, Equiv.Perm.smul_def]
      exact e
    · exact (stepsOK_congr (w.map lst) _ _ fun i hi => lab_succ p i (by simpa using hi)).mp
        (stepsOK_of_fit hl w _ o.2 hf.2)

/-- **The parity of the lines of a nonzero entry of a block in Kronecker coordinates at two outer labels** is the
parity of the lines of its words between them. -/
theorem kron_wordPar_line (hγ : ∀ x t, γ x t = gl x (coordLabels Φ σ x t).1)
    (hl : ∀ x t (π : Equiv.Perm J₀), lst x = some π → (coordLabels Φ σ x t).2 = π (coordLabels Φ σ x t).1)
    (hgl0 : ∀ x, lst x = none → gl x = fun _ => 0) {wo wi : List (Fin n)} (hwo : LineSplit lst wo)
    (hwi : LineSplit lst wi) (b d : J₀) (M : Matrix (Φ.Idx (ofList σ wo) b d) (Φ.Idx (ofList σ wi) b d) ℂ)
    (o : WordIdx (pdim Φ σ) wo) (i : WordIdx (pdim Φ σ) wi)
    (h : (kronAt Φ σ wo b d * M * (kronAt Φ σ wi b d)ᴴ) o i ≠ 0) :
    wordPar γ wo o + wordPar γ wi i = lineOffW lst gl wo b d + lineOffW lst gl wi b d := by
  obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne h
  obtain ⟨q, hq0, hql, hqf⟩ := exists_fit_of_kronAt_ne Φ σ wo b d o ξ hξ
  obtain ⟨p, hp0, hpl, hpf⟩ := exists_fit_of_kronAt_ne Φ σ wi b d i η hη
  rw [wordPar_eq_linePar Φ σ gl γ hγ wo q o hqf, wordPar_eq_linePar Φ σ gl γ hγ wi p i hpf,
    linePar_eq_lineOffW lst gl hgl0 hwo _ (stepsOK_of_fit Φ σ lst hl wo q o hqf),
    linePar_eq_lineOffW lst gl hgl0 hwi _ (stepsOK_of_fit Φ σ lst hl wi p i hpf), lab_zero, lab_zero, lab_last,
    lab_last, hq0, hql, hp0, hpl]

end Fit

/-! ## The configured family commutes with the parity -/

section CfgParity

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (hPl : ∀ x t s s', P x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (Γ : ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → ZMod 2)

open scoped Notation.Wo_Wi

include hPl hPgl in
/-- **The configured family of an atom in Kronecker coordinates commutes with the parity operators of its words**,
when the projectors of the readers commute with the parity operators of the letters (`hΓP`, `hΓg`) and the family of the
atom commutes with the parity operators of its words read on the fibre (`hΨ`). -/
theorem kronCfg_comm_grading (hΓP : ∀ x t, gradingOp (Γ x) * P x t = P x t * gradingOp (Γ x))
    (hΓg : ∀ x t, gradingOp (Γ x) * Pg x t = Pg x t * gradingOp (Γ x))
    (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (hΨ : (kronAt Φ (someL σ') Wo b c)ᴴ * posOp Wo (gradFam Γ) * kronAt Φ (someL σ') Wo b c * Ψ a b c =
      Ψ a b c * ((kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ) * kronAt Φ (someL σ') Wi b c)) :
    posOp Wo (gradFam Γ) *
        (kronAt Φ (someL σ') Wo b c * cfgFamily ρ roleOf Φ (someL σ') P Pg Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ) =
      kronAt Φ (someL σ') Wo b c * cfgFamily ρ roleOf Φ (someL σ') P Pg Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ *
        posOp Wi (gradFam Γ) := by
  rw [kron_cfgFamily ρ roleOf Φ (someL σ') P Pg Ψ hPl hPgl a b c]
  have hG := labelDiag_gradFam Γ
  have e1 := kronAt_posOp Φ (someL σ') Wo _ hG b c
  have e2 := kronAt_conj_posOp Φ (someL σ') Wi _ hG b c
  have hK : posOp Wo (gradFam Γ) * (kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ) =
      kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ) := by
    calc posOp Wo (gradFam Γ) * (kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ)
        = posOp Wo (gradFam Γ) * kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') Wo b c * (kronAt Φ (someL σ') Wo b c)ᴴ * posOp Wo (gradFam Γ) *
          kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ := by rw [e1]
      _ = kronAt Φ (someL σ') Wo b c * ((kronAt Φ (someL σ') Wo b c)ᴴ * posOp Wo (gradFam Γ) *
          kronAt Φ (someL σ') Wo b c * Ψ a b c) * (kronAt Φ (someL σ') Wi b c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') Wo b c * (Ψ a b c * ((kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ) *
          kronAt Φ (someL σ') Wi b c)) * (kronAt Φ (someL σ') Wi b c)ᴴ := by rw [hΨ]
      _ = kronAt Φ (someL σ') Wo b c * Ψ a b c * ((kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ) *
          (kronAt Φ (someL σ') Wi b c * (kronAt Φ (someL σ') Wi b c)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') Wo b c * Ψ a b c * ((kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ)) := by
          rw [e2]
      _ = kronAt Φ (someL σ') Wo b c * Ψ a b c * (kronAt Φ (someL σ') Wi b c)ᴴ * posOp Wi (gradFam Γ) := by
          simp only [Matrix.mul_assoc]
  exact sandwich_comm
    (posOp_comm_of_letterComm Γ Wo _ (letterComm_outProj ρ roleOf Φ _ _ _ (fun x => gradingOp (Γ x)) hΓP hΓg _)) hK
    (posOp_comm_of_letterComm Γ Wi _ (letterComm_inProj roleOf Φ _ _ _ (fun x => gradingOp (Γ x)) hΓP hΓg _))

end CfgParity

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
