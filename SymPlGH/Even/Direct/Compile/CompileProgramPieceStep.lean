module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutsIter

/-!
# The step of the descent of a cut as a program

See Lemma 14.34. One step of the descent of a cut (`stepP`), read from the code of the
current node and the table of lengths, as a structured program (`stepProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The bit encoding of a cursor. -/
abbrev curB : BitEncoding (ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB BB)
/-- The bit encoding of a wrap. -/
abbrev WrapB : BitEncoding Wrap := prodBitEncoding NB NB
/-- The bit encoding of a step result. -/
abbrev sRB : BitEncoding StepRes :=
  prodBitEncoding BB (prodBitEncoding (prodBitEncoding BB NB) (prodBitEncoding curB (optionBitEncoding WrapB)))
/-- The bit encoding of a program with its lengths. -/
abbrev PLB : BitEncoding (DecoProgram × List ℕ) := prodBitEncoding decoProgramBits LNB
/-- The bit encoding of the input of a step. -/
abbrev StepInB : BitEncoding ((ℕ × ℕ × Bool) × (DecoProgram × List ℕ)) := prodBitEncoding curB PLB

section Builders

variable {I : Type} {eI : BitEncoding I}

/-- A stop of the descent. -/
def stopProgram (e : Program I Bool eI BB) (a : Program I ℕ eI NB) : Program I StepRes eI sRB :=
  (constant eI BB true).fanout ((e.fanout a).fanout (constant eI _ ((0,0,false),none)))

/-- Running the program `stopProgram e a` on `i` returns `stopR (e.run i) (a.run i)`. -/
@[simp] theorem stopProgram_run (e : Program I Bool eI BB) (a : Program I ℕ eI NB) (i : I) :
    (stopProgram e a).run i = stopR (e.run i) (a.run i) := by
  simp [stopProgram, constant_run]

/-- A step of the descent. -/
def goProgram (j k : Program I ℕ eI NB) (fr : Program I Bool eI BB) (w : Program I (Option Wrap) eI (optionBitEncoding WrapB)) :
    Program I StepRes eI sRB :=
  (constant eI BB false).fanout ((constant eI _ (false,0)).fanout ((j.fanout (k.fanout fr)).fanout w))

/-- Running the program `goProgram j k fr w` on `i` returns `goR (j.run i) (k.run i) (fr.run i) (w.run
i)`. -/
@[simp] theorem goProgram_run (j k : Program I ℕ eI NB) (fr : Program I Bool eI BB)
    (w : Program I (Option Wrap) eI (optionBitEncoding WrapB)) (i : I) :
    (goProgram j k fr w).run i = goR (j.run i) (k.run i) (fr.run i) (w.run i) := by
  simp [goProgram, constant_run]

/-- A wrap with a fixed tag. -/
def wrapP (tag : ℕ) (a : Program I ℕ eI NB) : Program I (Option Wrap) eI (optionBitEncoding WrapB) :=
  (optionSome WrapB).comp ((constant eI NB tag).fanout a)

/-- Running the program `wrapP tag a` on `i` returns `some (tag,a.run i)`. -/
@[simp] theorem wrapProgram_run (tag : ℕ) (a : Program I ℕ eI NB) (i : I) : (wrapP tag a).run i = some (tag,a.run i) := by
  simp [wrapP, constant_run]

/-- `a ≤ b`. -/
def leP (a b : Program I ℕ eI NB) : Program I Bool eI BB := notP (lessThan.comp (b.fanout a))

/-- Running the program `leP a b` on `i` returns `decide (a.run i ≤ b.run i)`. -/
@[simp] theorem leP_run (a b : Program I ℕ eI NB) (i : I) : (leP a b).run i = decide (a.run i ≤ b.run i) := by
  simp [leP, lessThan_run, not_decide_lt]

/-- `a < b`. -/
def ltP (a b : Program I ℕ eI NB) : Program I Bool eI BB := lessThan.comp (a.fanout b)

/-- Running the program `ltP a b` on `i` returns `decide (a.run i < b.run i)`. -/
@[simp] theorem ltP_run (a b : Program I ℕ eI NB) (i : I) : (ltP a b).run i = decide (a.run i < b.run i) := by
  simp [ltP, lessThan_run]

/-- `a = b`. -/
def eqP (a b : Program I ℕ eI NB) : Program I Bool eI BB := equal.comp (a.fanout b)

/-- Running the program `eqP a b` on `i` returns `decide (a.run i = b.run i)`. -/
@[simp] theorem eqP_run (a b : Program I ℕ eI NB) (i : I) : (eqP a b).run i = decide (a.run i = b.run i) := by
  simp [eqP, equal_run]

end Builders

/-- **One step of the descent**, input `((i, k, front), (ps, lens))`. -/
def stepProgram : Program ((ℕ × ℕ × Bool) × (DecoProgram × List ℕ)) StepRes StepInB sRB :=
  let I := StepInB
  let i : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let k : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let fr : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ LNB).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) I LNB := (projectSecond _ LNB).comp (projectSecond _ _)
  let lenOf (j : Program _ ℕ I NB) : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (j.fanout lens)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    decoCodeProgram.comp ((selectFramedListGetD decoNodeBits .empty).comp (i.fanout ps))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let isTag (t : ℕ) : Program _ Bool I BB := eqP tag (constant I NB t)
  let L : Program _ ℕ I NB := lenOf i
  let zero : Program _ ℕ I NB := constant I NB 0
  let tt : Program _ Bool I BB := constant I BB true
  let ff : Program _ Bool I BB := constant I BB false
  let none' : Program _ (Option Wrap) I (optionBitEncoding WrapB) := constant I _ none
  let catBr : Program _ StepRes I sRB :=
    ifProgram (ltP a1 i)
      (ifProgram (ltP a2 i)
        (ifProgram fr
          (ifProgram (leP k (lenOf a1)) (goProgram a1 k tt none')
            (goProgram a2 (subtract.comp (k.fanout (lenOf a1))) tt (wrapP 0 a1)))
          (ifProgram (leP (lenOf a1) k) (goProgram a2 (subtract.comp (k.fanout (lenOf a1))) ff none')
            (goProgram a1 k ff (wrapP 1 a2))))
        (goProgram a1 k fr none'))
      (ifProgram (ltP a2 i) (goProgram a2 k fr none') (stopProgram ff i))
  let dualBr : Program _ StepRes I sRB :=
    ifProgram (ltP a1 i) (goProgram a1 (subtract.comp ((lenOf a1).fanout k)) (notP fr) (wrapP 2 zero)) (stopProgram ff i)
  let decoBr : Program _ StepRes I sRB :=
    ifProgram (ltP a2 i) (goProgram a2 k fr (wrapP 3 a1)) (stopProgram ff i)
  ifProgram (andP fr (leP L k)) (stopProgram ff i)
    (ifProgram (andP (notP fr) (eqP k zero)) (stopProgram ff i)
      (ifProgram (andP (notP fr) (leP L k)) (stopProgram tt zero)
        (ifProgram (isTag 1) (ifProgram fr (stopProgram tt zero) (stopProgram ff i))
          (ifProgram (isTag 2) catBr
            (ifProgram (isTag 3) dualBr
              (ifProgram (isTag 4) decoBr (stopProgram ff i)))))))

/-- Running the program `stepProgram` on `((i,k,front),(ps,lens))` returns `stepP ps (fun j =>
lens.getD j 0) i k front`. -/
theorem stepProgram_run (i k : ℕ) (front : Bool) (ps : DecoProgram) (lens : List ℕ) :
    stepProgram.run ((i,k,front),(ps,lens)) = stepP ps (fun j => lens.getD j 0) i k front := by
  have hn : ps[i]?.getD DecoNode.empty = node ps i := by
    unfold node; rw [List.getD_eq_getElem?_getD]
  simp only [stepProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andP_run, notP_run, leP_run, ltP_run, eqP_run, constant_run, stopProgram_run, goProgram_run, wrapProgram_run,
    selectFramedListGetD_run, decoCodeProgram_run, subtract_run, hn]
  unfold stepP
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : front = true ∧ lens[i]?.getD 0 ≤ k
  · obtain ⟨rfl,h1⟩ := h1
    simp [h1]
  by_cases h2 : front = false ∧ k = 0
  · obtain ⟨rfl,rfl⟩ := h2
    simp
  by_cases h3 : front = false ∧ lens[i]?.getD 0 ≤ k
  · obtain ⟨rfl,h3⟩ := h3
    have : k ≠ 0 := fun h => h2 ⟨rfl,h⟩
    simp [h3, this]
  have hlt1 : front = true → ¬ lens[i]?.getD 0 ≤ k := fun h h' => h1 ⟨h,h'⟩
  have hk0 : front = false → k ≠ 0 := fun h h' => h2 ⟨h,h'⟩
  have hlt3 : front = false → ¬ lens[i]?.getD 0 ≤ k := fun h h' => h3 ⟨h,h'⟩
  cases front
  · have a := hk0 rfl
    have b := hlt3 rfl
    rcases node ps i with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨l,r⟩ | j | ⟨h,j⟩
    · simp [decoNodeCode, a, b]
    · simp [decoNodeCode, a, b]
    · by_cases hl' : l < i <;> by_cases hr' : r < i <;> by_cases hk : lens[l]?.getD 0 ≤ k <;>
        simp [decoNodeCode, a, b, hl', hr', hk]
    · by_cases hj : j < i <;> simp [decoNodeCode, a, b, hj]
    · by_cases hj : j < i <;> simp [decoNodeCode, a, b, hj]
  · have b := hlt1 rfl
    rcases node ps i with _ | ⟨⟨x,o⟩,⟨y,z⟩⟩ | ⟨l,r⟩ | j | ⟨h,j⟩
    · simp [decoNodeCode, b]
    · simp [decoNodeCode, b]
    · by_cases hl' : l < i <;> by_cases hr' : r < i <;> by_cases hk : k ≤ lens[l]?.getD 0 <;>
        simp [decoNodeCode, b, hl', hr', hk]
    · by_cases hj : j < i <;> simp [decoNodeCode, b, hj]
    · by_cases hj : j < i <;> simp [decoNodeCode, b, hj]

end SymPlGH.Record.Direct.CompileProg
