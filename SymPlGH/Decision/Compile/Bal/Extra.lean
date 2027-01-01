module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Compile.Parts

/-!
# Further identities between matrix expressions

Theorem 41.3 (`L_{x,y} = 0` is checked on a basis for each space) and Theorem 45.2 (the question whether the
matrix data exist includes all final zero tests). Besides the checks of the word
lemma, a shape lists identities between matrix expressions (`Shape.extra`): postfix token lists over
the matrices of the list, identities, products, Kronecker products, adjoints, sums and negatives,
evaluated by a stack machine that tracks the sizes (`mres`). The same machine runs on flat matrices
(`fOps`) and on symbolic matrices (`sOps`), and evaluation commutes with it (`mres_eval`). An identity
holds when both sides are well formed of equal sizes and their values agree (`Shape.Extra`); it is
one formula (`Shape.extraF`, `Shape.extra_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile

/-- Matrix operations with explicit sizes. -/
structure MOps (α : Type) where
  mat : ℕ → α
  idm : ℕ → α
  mul : ℕ → ℕ → ℕ → α → α → α
  kron : ℕ → ℕ → ℕ → ℕ → α → α → α
  adj : ℕ → ℕ → α → α
  add : ℕ → ℕ → α → α → α
  neg : ℕ → ℕ → α → α

variable {α : Type} (o : MOps α) (rows cols : ℕ → ℕ)

/-- One step of the stack machine of matrix expressions. -/
def mstep : Option (List (ℕ × ℕ × α)) → MTok → Option (List (ℕ × ℕ × α))
  | some st, (0, k, _) => some ((rows k, cols k, o.mat k) :: st)
  | some st, (1, n, _) => some ((n, n, o.idm n) :: st)
  | some (b :: a :: st), (2, _, _) =>
      if a.2.1 = b.1 then some ((a.1, b.2.1, o.mul a.1 a.2.1 b.2.1 a.2.2 b.2.2) :: st) else none
  | some (b :: a :: st), (3, _, _) =>
      some ((a.1 * b.1, a.2.1 * b.2.1, o.kron a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2) :: st)
  | some (a :: st), (4, _, _) => some ((a.2.1, a.1, o.adj a.1 a.2.1 a.2.2) :: st)
  | some (b :: a :: st), (5, _, _) =>
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then some ((a.1, a.2.1, o.add a.1 a.2.1 a.2.2 b.2.2) :: st) else none
  | some (a :: st), (6, _, _) => some ((a.1, a.2.1, o.neg a.1 a.2.1 a.2.2) :: st)
  | _, _ => none

/-- The value of a token list: exactly one matrix on the stack. -/
def mres (ts : List MTok) : Option (ℕ × ℕ × α) :=
  match ts.foldl (mstep o rows cols) (some []) with
  | some [a] => some a
  | _ => none

/-- Operations on flat matrices for the data `mat`. -/
def fOps (mat : ℕ → FM) : MOps FM where
  mat := mat
  idm := fid
  mul := fmul
  kron := fkron
  adj := fadj
  add r c A B := fbox r c (A + B)
  neg r c A := fbox r c (-A)

/-- Operations on symbolic matrices for the data `M`. -/
def sOps (M : ℕ → SM) : MOps SM where
  mat := M
  idm := idS
  mul := mulS
  kron := kronS
  adj := adjS
  add := addS
  neg r c A := scaleS r c (CP.int (-1)) A

/-- Evaluate the matrix of a stack entry. -/
def evE (y : ℕ → ℝ) (a : ℕ × ℕ × SM) : ℕ × ℕ × FM := (a.1, a.2.1, SM.eval y a.2.2)

/-- Boxing the negative of a flat matrix is boxing it and multiplying by `-1`. -/
theorem fbox_neg (r c : ℕ) (F : FM) : fbox r c (-F) = (-1 : ℂ) • fbox r c F := by
  funext i j; simp only [fbox, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- One step of the symbolic matrix machine evaluates to the step of the flat machine at the stored
    matrices. -/
theorem mstep_eval (y : ℕ → ℝ) (M : ℕ → SM) (mat : ℕ → FM) (hM : ∀ k, SM.eval y (M k) = mat k)
    (st : Option (List (ℕ × ℕ × SM))) (t : MTok) :
    (mstep (sOps M) rows cols st t).map (List.map (evE y)) =
      mstep (fOps mat) rows cols (st.map (List.map (evE y))) t := by
  rcases st with _ | st
  · cases t; rfl
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | op, k, z⟩ <;>
    rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩ <;>
    simp only [mstep, Option.map_some, Option.map_none, List.map_cons, List.map_nil, evE] <;>
    (try split_ifs) <;>
    simp [evE, sOps, fOps, hM k, eval_idS, eval_adjS, eval_mulS, eval_kronS, eval_addS,
      eval_scaleS, fbox_neg]

/-- The symbolic matrix machine evaluates to the flat matrix machine at the stored matrices. -/
theorem mres_eval (y : ℕ → ℝ) (M : ℕ → SM) (mat : ℕ → FM) (hM : ∀ k, SM.eval y (M k) = mat k)
    (ts : List MTok) : (mres (sOps M) rows cols ts).map (evE y) = mres (fOps mat) rows cols ts := by
  have h : ∀ (ts : List MTok) (st : Option (List (ℕ × ℕ × SM))),
      (ts.foldl (mstep (sOps M) rows cols) st).map (List.map (evE y)) =
        ts.foldl (mstep (fOps mat) rows cols) (st.map (List.map (evE y))) := by
    intro ts
    induction ts with
    | nil => intro st; rfl
    | cons t ts ih => intro st; rw [List.foldl_cons, List.foldl_cons, ih, mstep_eval rows cols y M mat hM]
  have := h ts (some [])
  simp only [Option.map_some, List.map_nil] at this
  unfold mres
  rw [← this]
  rcases ts.foldl (mstep (sOps M) rows cols) (some []) with _ | _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

namespace Shape

variable (s : Shape)

/-- **The further identities** hold for the flat matrices `A`: both sides are
well formed with equal sizes and agree in their box. -/
def Extra (A : ℕ → FM) : Prop :=
  ∀ e ∈ s.extra, ∃ (r c : ℕ) (F G : FM), mres (fOps (s.mat A)) s.rows s.cols e.1 = some (r, c, F) ∧
    mres (fOps (s.mat A)) s.rows s.cols e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G

/-- The formula of one identity. -/
def extraOne (M : ℕ → SM) (e : List MTok × List MTok) : RFormula :=
  match mres (sOps M) s.rows s.cols e.1, mres (sOps M) s.rows s.cols e.2 with
  | some (r, c, S), some (r', c', T) => if r = r' ∧ c = c' then eqF r c S T else .ff
  | _, _ => .ff

/-- The formulas of the further identities. -/
def extraF (M : ℕ → SM) : List RFormula := s.extra.map (s.extraOne M)

variable {s}

/-- When the symbolic matrices evaluate to the matrices of the shape, the extra identities hold
    exactly when their formulas hold. -/
theorem extra_iff {M : ℕ → SM} {A : ℕ → FM} {y : ℕ → ℝ} (hM : ∀ k, SM.eval y (M k) = s.mat A k) :
    s.Extra A ↔ ∀ φ ∈ s.extraF M, φ.Holds y := by
  have key : ∀ e : List MTok × List MTok, (∃ (r c : ℕ) (F G : FM),
      mres (fOps (s.mat A)) s.rows s.cols e.1 = some (r, c, F) ∧
      mres (fOps (s.mat A)) s.rows s.cols e.2 = some (r, c, G) ∧ fbox r c F = fbox r c G) ↔
      (s.extraOne M e).Holds y := by
    intro e
    rw [← mres_eval s.rows s.cols y M (s.mat A) hM, ← mres_eval s.rows s.cols y M (s.mat A) hM]
    unfold extraOne
    rcases mres (sOps M) s.rows s.cols e.1 with _ | ⟨r, c, S⟩ <;>
      rcases mres (sOps M) s.rows s.cols e.2 with _ | ⟨r', c', T⟩
    · simp [RFormula.Holds]
    · simp [RFormula.Holds]
    · simp [RFormula.Holds]
    · simp only [Option.map_some, evE, Option.some.injEq, Prod.mk.injEq]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [holds_eqF]
        constructor
        · rintro ⟨r₁, c₁, F, G, ⟨rfl, rfl, rfl⟩, ⟨-, -, rfl⟩, h⟩; exact h
        · intro h; exact ⟨r, c, _, _, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, h⟩
      · simp only [RFormula.Holds, iff_false]
        rintro ⟨r₁, c₁, F, G, ⟨rfl, rfl, rfl⟩, ⟨h₁, h₂, rfl⟩, -⟩
        exact h ⟨h₁.symm, h₂.symm⟩
  simp only [Extra, extraF, List.mem_map]
  constructor
  · rintro h φ ⟨e, he, rfl⟩; exact (key e).1 (h e he)
  · intro h e he; exact (key e).2 (h _ ⟨e, he, rfl⟩)

end Shape

end SymPlGH.Decision.Compile.Bal
