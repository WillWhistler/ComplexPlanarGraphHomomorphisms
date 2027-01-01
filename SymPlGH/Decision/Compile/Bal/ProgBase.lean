module

public import SymPlGH.Decision.Compile.Bal.Shape
public import SymPlGH.Decision.Compile.ProgSM

/-!
# Programs for shapes over a reference

Theorem 45.2: the finite sentence is computed from the shape. Programs of the embedded
language reading a shape over a reference (`shapeT`) and its fields, and computable catamorphisms of
postfix word tokens: a stack fold of an algebra over the tokens of a word computes the
catamorphism of the decoded word (`acata_eq`, `acata_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

/-- Matrix expression tokens. -/
abbrev mtokT : Ty := .prod .nat (.prod .nat .nat)
/-- Blocks of decompositions. -/
abbrev eblT : Ty := .prod .nat (.prod (.list .nat) .nat)
/-- Generators. -/
abbrev genT : Ty := .prod (.list .nat) (.prod (.list .nat) .nat)
/-- Listed maps. -/
abbrev bmT : Ty := .prod .nat (.prod .nat (.prod (.list .nat) .nat))
/-- Matrices of the list. -/
abbrev slotT : Ty := .prod .nat (.prod .nat (.option (.list (.list numT))))
/-- Queries. -/
abbrev queryT : Ty := .prod (.list .nat) (.prod (.list .nat) (.list (.list .nat)))
/-- Further identities. -/
abbrev extraT : Ty := .prod (.list mtokT) (.list mtokT)

/-- **Shapes over a reference.** -/
abbrev shapeT : Ty :=
  .prod (.list .nat) (.prod .nat (.prod (.list slotT) (.prod (.list (.list .nat))
    (.prod (.list (.list .nat)) (.prod (.list bmT) (.prod (.list (.list (.list eblT)))
      (.prod (.list genT) (.prod (.list genT) (.prod (.list queryT) (.prod (.list extraT)
        (.prod .nat (.prod (.list (.list .nat)) (.list (.list .nat))))))))))))))

example : shapeT.denote = Shape := rfl

/-! ### Catamorphisms of word tokens -/

section Cata

variable {β : Type} (e : β) (lf : ℕ → β) (nd : β → β → β)

/-- The catamorphism of a word in letter numbers. -/
def wcata : Word ℕ → β
  | .empty => e
  | .letter c => lf c
  | .tensor U V => nd (wcata U) (wcata V)

/-- One step of the stack fold of an algebra over postfix word tokens. -/
def astep : Option (List β) → ℕ → Option (List β)
  | Option.some st, 0 => Option.some (e :: st)
  | Option.some (v :: u :: st), 1 => Option.some (nd u v :: st)
  | Option.some st, c + 2 => Option.some (lf c :: st)
  | _, _ => none

/-- The word step started from failure stays failed. -/
theorem foldl_astep_none : ∀ l : List ℕ, l.foldl (astep e lf nd) none = none
  | [] => rfl
  | t :: l => by
    rw [List.foldl_cons, show astep e lf nd none t = none by cases t <;> rfl, foldl_astep_none l]

/-- Folding the word-building step over any list from `none` gives `none`. -/
theorem foldl_wstep_none : ∀ l : List ℕ, l.foldl wstep none = none
  | [] => rfl
  | t :: l => by
    rw [List.foldl_cons, show wstep none t = none by cases t <;> rfl, foldl_wstep_none l]

/-- Folding the word step on folded words is folding the plain word step and then folding. -/
theorem foldl_astep : ∀ (l : List ℕ) (ws : List (Word ℕ)),
    l.foldl (astep e lf nd) (Option.some (ws.map (wcata e lf nd))) =
      (l.foldl wstep (Option.some ws)).map (List.map (wcata e lf nd))
  | [], _ => rfl
  | 0 :: l, ws => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_astep l (.empty :: ws)
  | 1 :: l, [] => by
    rw [List.foldl_cons, List.foldl_cons]
    show l.foldl _ none = (l.foldl wstep none).map _
    rw [foldl_astep_none, foldl_wstep_none]; rfl
  | 1 :: l, [w] => by
    rw [List.foldl_cons, List.foldl_cons]
    show l.foldl _ none = (l.foldl wstep none).map _
    rw [foldl_astep_none, foldl_wstep_none]; rfl
  | 1 :: l, v :: u :: ws => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_astep l (.tensor u v :: ws)
  | (c + 2) :: l, ws => by
    rw [List.foldl_cons, List.foldl_cons]
    exact foldl_astep l (.letter c :: ws)

/-- The result of the stack fold: the single value left, or the value of the empty word. -/
def acata (l : List ℕ) : β :=
  match l.foldl (astep e lf nd) (Option.some []) with
  | Option.some [x] => x
  | _ => e

/-- **The stack fold computes the catamorphism of the decoded word.** -/
theorem acata_eq (l : List ℕ) : acata e lf nd l = wcata e lf nd (decW l) := by
  have h := foldl_astep e lf nd l []
  rw [List.map_nil] at h
  unfold acata decW
  rw [h]
  rcases l.foldl wstep (Option.some []) with _ | ws
  · rfl
  · rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> rfl

end Cata

variable {P B : Ty}

/-- The step program of the stack fold, the algebra given by computable functions of a
parameter. -/
def astepP (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd) :
    Expr [.prod P (.prod (.option (.list B)) .nat)] (.option (.list B)) :=
  .optCase (fst (snd v0)) (.const none)
    (.cond (natEq (snd (snd v1)) (.const 0))
      (some (cons (.comp (σ := P) (τ := B) e he (fst v1)) v0))
      (.cond (natEq (snd (snd v1)) (.const 1))
        (.listCase v0 (.const none)
          (.listCase v1 (.const none)
            (some (cons (.comp (σ := .prod P (.prod B B)) (τ := B) nd hn
              (.pair (fst (.var (.there (.there (.there (.there (.there .here)))))))
                (.pair v0 (.var (.there (.there .here)))))) v1))))
        (some (cons (.comp (σ := .prod P .nat) (τ := B) lf hl
          (.pair (fst v1) (natSub (snd (snd v1)) (.const 2)))) v0))))

/-- The program `astepP` evaluates to `astep` at the values of its arguments. -/
theorem eval_astepP (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd)
    (x : P.denote × (Option (List B.denote) × ℕ)) :
    (astepP e he lf hl nd hn).eval (x, ()) =
      astep (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1, (u, v))) x.2.1 x.2.2 := by
  obtain ⟨p, o, t⟩ := x
  rcases o with _ | st
  · cases t <;> rfl
  · rcases t with _ | _ | c
    · rfl
    · rcases st with _ | ⟨v, _ | ⟨u, st⟩⟩ <;> rfl
    · rfl

/-- `astep` is computable in its arguments. -/
theorem astepP_computable (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd) :
    Computable fun x : P.denote × (Option (List B.denote) × ℕ) =>
      astep (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1, (u, v))) x.2.1 x.2.2 :=
  (computable_closed (astepP e he lf hl nd hn) rfl).of_eq (eval_astepP e he lf hl nd hn)

/-- **The stack fold of a computable algebra.** -/
def acataP (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd) :
    Expr [.prod P (.list .nat)] B :=
  .optCase
    (.fold (snd v0) (.const (Option.some []))
      (.comp (σ := .prod P (.prod (.option (.list B)) .nat)) (τ := .option (.list B))
        (fun x => astep (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1, (u, v))) x.2.1 x.2.2)
        (astepP_computable e he lf hl nd hn) (.pair (fst v2) (.pair v1 v0))))
    (.comp (σ := P) (τ := B) e he (fst v0))
    (.listCase v0 (.comp (σ := P) (τ := B) e he (fst v1))
      (.listCase v1 v0 (.comp (σ := P) (τ := B) e he (fst (.var (.there (.there (.there (.there (.there .here))))))))))

/-- The program `acataP` evaluates to `acata (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1,
    (u, v))) x.2`. -/
theorem eval_acataP (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd)
    (x : P.denote × List ℕ) :
    (acataP e he lf hl nd hn).eval (x, ()) =
      acata (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1, (u, v))) x.2 := by
  obtain ⟨p, l⟩ := x
  unfold acata
  change (fun F : Option (List B.denote) => Option.casesOn (motive := fun _ => B.denote) F (e p)
      fun st => List.casesOn (motive := fun _ => B.denote) st (e p)
        fun x xs => List.casesOn (motive := fun _ => B.denote) xs x fun _ _ => e p)
    (l.foldl (fun acc t => astep (e p) (fun c => lf (p, c)) (fun u v => nd (p, (u, v))) acc t)
      (Option.some [])) = _
  generalize l.foldl (fun acc t => astep (e p) (fun c => lf (p, c)) (fun u v => nd (p, (u, v))) acc t)
    (Option.some []) = F
  rcases F with _ | ⟨_ | ⟨x, _ | ⟨y, st⟩⟩⟩ <;> rfl

/-- **Catamorphisms of decoded word tokens are computable.** -/
theorem acata_computable (e : P.denote → B.denote) (he : Computable e)
    (lf : P.denote × ℕ → B.denote) (hl : Computable lf)
    (nd : P.denote × (B.denote × B.denote) → B.denote) (hn : Computable nd) :
    Computable fun x : P.denote × List ℕ =>
      wcata (e x.1) (fun c => lf (x.1, c)) (fun u v => nd (x.1, (u, v))) (decW x.2) :=
  ((computable_closed (acataP e he lf hl nd hn) rfl).of_eq (eval_acataP e he lf hl nd hn)).of_eq
    fun x => acata_eq _ _ _ x.2

end SymPlGH.Decision.Compile.Bal.Prog
