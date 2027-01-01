module

public import SymPlGH.Decision.Compile.Bal.Sym

/-!
# Symbolic readings of the passages

Lemma 43.2, second item of the data: the passage `c_{U,X}` of a symmetric word
through an object is cabled from the passages of its letters (`LetterPassages.cable`), the passage
through a general word passes its letters in order (`LetterPassages.pass`), and likewise through a
symmetric word (`passSym`). Their readings are symbolic matrices built from the matrices of the
letter passages along the bracketings of the words (`Shape.scab`, `Shape.spass`, `Shape.spassS`),
including the actions of the reference at the empty words (`Model.eval_scab`, ...).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The code of a symmetric letter. -/
def scode (a : s.Sym) : ℕ := a.val + 1

/-- The code of a general letter. -/
def gc : s.Sym ⊕ s.Rem → ℕ
  | .inl a => a.val + 1
  | .inr l => s.nsym + l.val + 1

/-- The code list of a symmetric word. -/
abbrev sl (U : Word s.Sym) : List ℕ := wcode s.scode U

/-- The code list of a general word. -/
abbrev gl' (X : Word (s.Sym ⊕ s.Rem)) : List ℕ := wcode s.gc X

/-- The symbolic left unitor inverse. -/
def sluI (lX : List ℕ) : SM := s.sadj (0 :: lX) lX (s.slu Ms lX)
/-- The symbolic right unitor inverse. -/
def sruI (lX : List ℕ) : SM := s.sadj (lX ++ [0]) lX (s.sru Ms lX)
/-- The symbolic associator `(X Y) Z → X (Y Z)`. -/
def sA (lX lY lZ : List ℕ) : SM := s.sP Ms (lX ++ (lY ++ lZ))
/-- The symbolic associator `X (Y Z) → (X Y) Z`. -/
def sAI (lX lY lZ : List ℕ) : SM := s.sadj ((lX ++ lY) ++ lZ) (lX ++ (lY ++ lZ)) (s.sA Ms lX lY lZ)

/-- **The symbolic cabled passage** of a symmetric word through an object with code list `lX`,
from the symbolic passages `Cs a` of the letters. -/
def scab (lX : List ℕ) (Cs : s.Sym → SM) : Word s.Sym → SM
  | .empty => s.scomp (0 :: lX) lX (lX ++ [0]) (s.sruI Ms lX) (s.slu Ms lX)
  | .letter a => Cs a
  | .tensor U V =>
    s.scomp ((s.sl U ++ s.sl V) ++ lX) (s.sl U ++ (s.sl V ++ lX)) (lX ++ (s.sl U ++ s.sl V))
      (s.scomp (s.sl U ++ (s.sl V ++ lX)) (s.sl U ++ (lX ++ s.sl V)) (lX ++ (s.sl U ++ s.sl V))
        (s.scomp (s.sl U ++ (lX ++ s.sl V)) ((s.sl U ++ lX) ++ s.sl V) (lX ++ (s.sl U ++ s.sl V))
          (s.scomp ((s.sl U ++ lX) ++ s.sl V) ((lX ++ s.sl U) ++ s.sl V) (lX ++ (s.sl U ++ s.sl V))
            (s.sA Ms lX (s.sl U) (s.sl V))
            (s.swr Ms (s.sl U ++ lX) (lX ++ s.sl U) (s.sl V) (scab lX Cs U)))
          (s.sAI Ms (s.sl U) lX (s.sl V)))
        (s.swl Ms (s.sl U) (s.sl V ++ lX) (lX ++ s.sl V) (scab lX Cs V)))
      (s.sA Ms (s.sl U) (s.sl V) lX)

/-- The index of the passage of the symmetric letter `b` through the general letter `L`. -/
def lidx (b : s.Sym) : s.Sym ⊕ s.Rem → ℕ
  | .inl a => s.swapIdx b a
  | .inr l => s.passIdx b l

/-- The symbolic passage of a symmetric word through a general letter. -/
def spl (U : Word s.Sym) (L : s.Sym ⊕ s.Rem) : SM := s.scab Ms [s.gc L] (fun b => Ms (s.lidx b L)) U

/-- **The symbolic passage of a symmetric word through a general word.** -/
def spass (U : Word s.Sym) : Word (s.Sym ⊕ s.Rem) → SM
  | .empty => s.scomp (s.sl U ++ [0]) (s.sl U) (0 :: s.sl U) (s.sluI Ms (s.sl U)) (s.sru Ms (s.sl U))
  | .letter L => s.spl Ms U L
  | .tensor X Y =>
    s.scomp (s.sl U ++ (s.gl' X ++ s.gl' Y)) ((s.sl U ++ s.gl' X) ++ s.gl' Y)
        ((s.gl' X ++ s.gl' Y) ++ s.sl U)
      (s.scomp ((s.sl U ++ s.gl' X) ++ s.gl' Y) ((s.gl' X ++ s.sl U) ++ s.gl' Y)
          ((s.gl' X ++ s.gl' Y) ++ s.sl U)
        (s.scomp ((s.gl' X ++ s.sl U) ++ s.gl' Y) (s.gl' X ++ (s.sl U ++ s.gl' Y))
            ((s.gl' X ++ s.gl' Y) ++ s.sl U)
          (s.scomp (s.gl' X ++ (s.sl U ++ s.gl' Y)) (s.gl' X ++ (s.gl' Y ++ s.sl U))
              ((s.gl' X ++ s.gl' Y) ++ s.sl U)
            (s.sAI Ms (s.gl' X) (s.gl' Y) (s.sl U))
            (s.swl Ms (s.gl' X) (s.sl U ++ s.gl' Y) (s.gl' Y ++ s.sl U) (spass U Y)))
          (s.sA Ms (s.gl' X) (s.sl U) (s.gl' Y)))
        (s.swr Ms (s.sl U ++ s.gl' X) (s.gl' X ++ s.sl U) (s.gl' Y) (spass U X)))
      (s.sAI Ms (s.sl U) (s.gl' X) (s.gl' Y))

/-- **The symbolic passage of a symmetric word through a symmetric word.** -/
def spassS (W : Word s.Sym) : Word s.Sym → SM
  | .empty => s.scomp (s.sl W ++ [0]) (s.sl W) (0 :: s.sl W) (s.sluI Ms (s.sl W)) (s.sru Ms (s.sl W))
  | .letter b => s.spl Ms W (.inl b)
  | .tensor X Y =>
    s.scomp (s.sl W ++ (s.sl X ++ s.sl Y)) ((s.sl W ++ s.sl X) ++ s.sl Y)
        ((s.sl X ++ s.sl Y) ++ s.sl W)
      (s.scomp ((s.sl W ++ s.sl X) ++ s.sl Y) ((s.sl X ++ s.sl W) ++ s.sl Y)
          ((s.sl X ++ s.sl Y) ++ s.sl W)
        (s.scomp ((s.sl X ++ s.sl W) ++ s.sl Y) (s.sl X ++ (s.sl W ++ s.sl Y))
            ((s.sl X ++ s.sl Y) ++ s.sl W)
          (s.scomp (s.sl X ++ (s.sl W ++ s.sl Y)) (s.sl X ++ (s.sl Y ++ s.sl W))
              ((s.sl X ++ s.sl Y) ++ s.sl W)
            (s.sAI Ms (s.sl X) (s.sl Y) (s.sl W))
            (s.swl Ms (s.sl X) (s.sl W ++ s.sl Y) (s.sl Y ++ s.sl W) (spassS W Y)))
          (s.sA Ms (s.sl X) (s.sl W) (s.sl Y)))
        (s.swr Ms (s.sl W ++ s.sl X) (s.sl X ++ s.sl W) (s.sl Y) (spassS W X)))
      (s.sAI Ms (s.sl W) (s.sl X) (s.sl Y))

end Shape

/-- The code list of every word is nonempty. -/
theorem wcode_ne_nil {α : Type} (code : α → ℕ) : ∀ U : Word α, wcode code U ≠ []
  | .empty => by simp
  | .letter _ => by simp
  | .tensor U _ => by simp [wcode_ne_nil code U]

/-- The letter list of every symmetric word is nonempty. -/
theorem Shape.sl_ne (s : Shape) (U : Word s.Sym) : s.sl U ≠ [] := wcode_ne_nil _ U
/-- The letter list of every general word is nonempty. -/
theorem Shape.gl_ne (s : Shape) (X : Word (s.Sym ⊕ s.Rem)) : s.gl' X ≠ [] := wcode_ne_nil _ X

/-- Every symmetric letter code is at most the number of codes. -/
theorem Shape.scode_le_ncode {s : Shape} (a : s.Sym) : s.scode a ≤ s.ncode := Shape.sym_le a

/-- Every letter code is at most the number of codes. -/
theorem Shape.gc_le_ncode {s : Shape} : ∀ x : s.Sym ⊕ s.Rem, s.gc x ≤ s.ncode
  | .inl a => Shape.sym_le a
  | .inr l => by
    have := l.isLt
    simp only [Shape.gc, Shape.ncode, Shape.nrem] at this ⊢
    omega

/-- The letter list of every symmetric word is inner. -/
theorem Shape.inner_sl {s : Shape} (U : Word s.Sym) : s.Inner (s.sl U) :=
  Shape.inner_wcode Shape.scode_le_ncode U

/-- The letter list of every general word is inner. -/
theorem Shape.inner_gl {s : Shape} (X : Word (s.Sym ⊕ s.Rem)) : s.Inner (s.gl' X) :=
  Shape.inner_wcode Shape.gc_le_ncode X

macro_rules
  | `(tactic| inner_codes) => `(tactic| ((try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil,
      Shape.inner_singleton, Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode,
      Shape.gc_le_ncode, Shape.inner_sl, Shape.inner_gl, Nat.zero_le, and_self, and_true, true_and] at *) <;>
      (try simp only [Shape.inner_append, Shape.inner_cons, Shape.inner_nil, Shape.inner_singleton,
        Shape.inner_zero, Shape.rcode_le, Shape.sym_le, Shape.rem_le, Shape.scode_le_ncode, Shape.gc_le_ncode, Shape.inner_sl,
        Shape.inner_gl, Nat.zero_le, and_self, and_true, true_and, *]) <;> done))

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ}

/-- The unit of the model has letter list `[0]`. -/
theorem ol_unit : M.r.ol (𝟙_ M.C) = [0] := by rw [M.r.ol_unit, M.u_eq]

/-- The symmetric letter `a` of the model has the one-letter list of its code. -/
theorem ol_D (a : s.Sym) : M.r.ol (M.D a) = [s.scode a] := M.ol_Lt _ (by omega)

/-- The remainder letter `l` of the model has the one-letter list of its code. -/
theorem ol_R (l : s.Rem) : M.r.ol (M.R l) = [s.nsym + l.val + 1] := M.ol_Lt _ (by omega)

/-- The realization of a symmetric word has its letter list. -/
theorem ol_real : ∀ U : Word s.Sym, M.r.ol (real M.D U) = s.sl U
  | .empty => M.ol_unit
  | .letter a => M.ol_D a
  | .tensor U V => by rw [real, M.r.ol_tensor, ol_real U, ol_real V]; rfl

/-- The realized letter `L` has the one-letter list of its code. -/
theorem ol_gl (L : s.Sym ⊕ s.Rem) : M.r.ol (gl M.R M.D L) = [s.gc L] := by
  cases L with
  | inl a => exact M.ol_D a
  | inr l => exact M.ol_R l

/-- The realization of a general word has its letter list. -/
theorem ol_greal : ∀ X : Word (s.Sym ⊕ s.Rem), M.r.ol (real (gl M.R M.D) X) = s.gl' X
  | .empty => M.ol_unit
  | .letter L => M.ol_gl L
  | .tensor U V => by rw [real, M.r.ol_tensor, ol_greal U, ol_greal V]; rfl

/-- The optional remainder `i` has the one-letter list of its code. -/
theorem ol_rem : ∀ i : Option s.Rem, M.r.ol (rem M.R i) = [s.rcode i]
  | none => M.ol_unit
  | some l => M.ol_R l


variable {X Y Z : M.C}

/-- The symbolic inverse left unitor evaluates to the reading of the inverse left unitor. -/
theorem eval_sluI (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX := by inner_codes) : SM.eval y (s.sluI Ms lX) = M.r.read (λ_ X).inv := by
  rw [← M.d.adjoint_leftUnitor]
  exact M.eval_sadj (by rw [M.r.ol_tensor, M.ol_unit, hX]; rfl) hX (M.eval_slu hM hX hne)

/-- The symbolic inverse right unitor evaluates to the reading of the inverse right unitor. -/
theorem eval_sruI (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX := by inner_codes) : SM.eval y (s.sruI Ms lX) = M.r.read (ρ_ X).inv := by
  rw [← M.d.adjoint_rightUnitor]
  exact M.eval_sadj (by rw [M.r.ol_tensor, M.ol_unit, hX]) hX (M.eval_sru hM hX hne)

/-- The symbolic associator `sA` evaluates to the reading of the associator. -/
theorem eval_sA (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX lY lZ : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hne : lX ≠ [])
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) (iZ : s.Inner lZ := by inner_codes) :
    SM.eval y (s.sA Ms lX lY lZ) = M.r.read (α_ X Y Z).hom :=
  M.eval_sassoc hM hX hY hZ hne iX iY iZ

/-- The symbolic inverse associator evaluates to the reading of the inverse associator. -/
theorem eval_sAI (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX lY lZ : List ℕ}
    (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hne : lX ≠ [])
    (iX : s.Inner lX := by inner_codes) (iY : s.Inner lY := by inner_codes) (iZ : s.Inner lZ := by inner_codes) :
    SM.eval y (s.sAI Ms lX lY lZ) = M.r.read (α_ X Y Z).inv := by
  rw [← M.d.adjoint_associator]
  exact M.eval_sadj (by rw [M.r.ol_tensor, M.r.ol_tensor, hX, hY, hZ])
    (by rw [M.r.ol_tensor, M.r.ol_tensor, hX, hY, hZ]) (M.eval_sA hM hX hY hZ hne iX iY iZ)

/-- **The symbolic cabled passage evaluates to the cabled passage.** -/
theorem eval_scab (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {lX : List ℕ} (hX : M.r.ol X = lX)
    (hne : lX ≠ []) (iX : s.Inner lX) (c : ∀ a : s.Sym, M.D a ⊗ X ⟶ X ⊗ M.D a) (Cs : s.Sym → SM)
    (hC : ∀ a, SM.eval y (Cs a) = M.r.read (c a)) :
    ∀ U : Word s.Sym, SM.eval y (s.scab Ms lX Cs U) = M.r.read (LetterPassages.cable c U)
  | .empty => by
    rw [Shape.scab, LetterPassages.cable]
    refine M.eval_scomp (by rw [M.r.ol_tensor, M.ol_unit, hX]; rfl) hX
      (by rw [M.r.ol_tensor, M.ol_unit, hX]) (M.eval_slu hM hX hne) (M.eval_sruI hM hX hne)
  | .letter a => hC a
  | .tensor U V => by
    have hU := M.ol_real U
    have hV := M.ol_real V
    have nU := s.sl_ne U
    rw [Shape.scab, LetterPassages.cable]
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hV, hX]) (by simp only [M.r.ol_tensor, hU, hV, hX])
      (by simp only [M.r.ol_tensor, hU, hV, hX]) (M.eval_sA hM hU hV hX nU) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hV, hX]) (by simp only [M.r.ol_tensor, hU, hV, hX])
      (by simp only [M.r.ol_tensor, hU, hV, hX])
      (M.eval_swl hM hU (by simp only [M.r.ol_tensor, hV, hX]) (by simp only [M.r.ol_tensor, hV, hX]) nU
        (eval_scab hM hX hne iX c Cs hC V)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hV, hX]) (by simp only [M.r.ol_tensor, hU, hV, hX])
      (by simp only [M.r.ol_tensor, hU, hV, hX]) (M.eval_sAI hM hU hX hV nU) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hV, hX]) (by simp only [M.r.ol_tensor, hU, hV, hX])
      (by simp only [M.r.ol_tensor, hU, hV, hX])
      (M.eval_swr hM (by simp only [M.r.ol_tensor, hU, hX]) (by simp only [M.r.ol_tensor, hU, hX]) hV
        (by simp [hne]) (s.sl_ne V) (eval_scab hM hX hne iX c Cs hC U)) ?_
    exact M.eval_sA hM hX hU hV hne

/-- In matching data, the passage of a symmetric letter past a letter reads as its listed passage
    slot. -/
theorem read_letter {Dt : M.WData} (hS : Dt.Matches) (b : s.Sym) :
    ∀ L : s.Sym ⊕ s.Rem, M.r.read (Dt.P.letter b L) = s.mat A (s.lidx b L)
  | .inl a => hS.swap b a
  | .inr l => hS.remPass b l

/-- In matching data, the symbolic passage of a symmetric word past a letter evaluates to the
    reading of the passage. -/
theorem eval_spl (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (U : Word s.Sym)
    (L : s.Sym ⊕ s.Rem) : SM.eval y (s.spl Ms U L) = M.r.read (Dt.P.passLetter U L) :=
  M.eval_scab hM (M.ol_gl L) (by simp) (Shape.inner_singleton.2 (Shape.gc_le_ncode L)) _ _
    (fun b => by rw [hM, M.read_letter hS]) U

/-- In matching data, the symbolic passage of a symmetric word past a general word evaluates to the
    reading of the passage. -/
theorem eval_spass (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (U : Word s.Sym) :
    ∀ X : Word (s.Sym ⊕ s.Rem), SM.eval y (s.spass Ms U X) = M.r.read (Dt.P.pass U X)
  | .empty => by
    rw [Shape.spass, LetterPassages.pass]
    have hU := M.ol_real U
    exact M.eval_scomp (by rw [M.r.ol_tensor, hU, M.ol_unit]) hU
      (by rw [M.r.ol_tensor, hU, M.ol_unit]; rfl) (M.eval_sru hM hU (s.sl_ne U))
      (M.eval_sluI hM hU (s.sl_ne U))
  | .letter L => M.eval_spl hM hS U L
  | .tensor X Y => by
    have hU := M.ol_real U
    have hX := M.ol_greal X
    have hY := M.ol_greal Y
    rw [Shape.spass, LetterPassages.pass]
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_sAI hM hU hX hY (s.sl_ne U)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_swr hM (by simp only [M.r.ol_tensor, hU, hX]) (by simp only [M.r.ol_tensor, hU, hX]) hY
        (by simp [s.gl_ne X]) (s.gl_ne Y) (eval_spass hM hS U X)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_sA hM hX hU hY (s.gl_ne X)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_swl hM hX (by simp only [M.r.ol_tensor, hU, hY]) (by simp only [M.r.ol_tensor, hU, hY])
        (s.gl_ne X) (eval_spass hM hS U Y)) ?_
    exact M.eval_sAI hM hX hY hU (s.gl_ne X)

/-- In matching data, the symbolic passage of a symmetric word past a symmetric word evaluates to
    the reading of the passage. -/
theorem eval_spassS (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) {Dt : M.WData} (hS : Dt.Matches) (W : Word s.Sym) :
    ∀ B : Word s.Sym, SM.eval y (s.spassS Ms W B) = M.r.read (passSym Dt.P W B)
  | .empty => by
    rw [Shape.spassS, passSym]
    have hU := M.ol_real W
    exact M.eval_scomp (by rw [M.r.ol_tensor, hU, M.ol_unit]) hU
      (by rw [M.r.ol_tensor, hU, M.ol_unit]; rfl) (M.eval_sru hM hU (s.sl_ne W))
      (M.eval_sluI hM hU (s.sl_ne W))
  | .letter b => M.eval_spl hM hS W (.inl b)
  | .tensor X Y => by
    have hU := M.ol_real W
    have hX := M.ol_real X
    have hY := M.ol_real Y
    rw [Shape.spassS, passSym]
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_sAI hM hU hX hY (s.sl_ne W)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_swr hM (by simp only [M.r.ol_tensor, hU, hX]) (by simp only [M.r.ol_tensor, hU, hX]) hY
        (by simp [s.sl_ne X]) (s.sl_ne Y) (eval_spassS hM hS W X)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_sA hM hX hU hY (s.sl_ne X)) ?_
    refine M.eval_scomp (by simp only [M.r.ol_tensor, hU, hX, hY])
      (by simp only [M.r.ol_tensor, hU, hX, hY]) (by simp only [M.r.ol_tensor, hU, hX, hY])
      (M.eval_swl hM hX (by simp only [M.r.ol_tensor, hU, hY]) (by simp only [M.r.ol_tensor, hU, hY])
        (s.sl_ne X) (eval_spassS hM hS W Y)) ?_
    exact M.eval_sAI hM hX hY hU (s.sl_ne X)

end Model

end SymPlGH.Decision.Compile.Bal
