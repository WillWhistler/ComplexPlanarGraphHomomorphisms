module

public import SymPlGH.Decision.Compile.Bal.Univ.OrdTok
public import SymPlGH.Decision.Compile.Bal.ProgFam1

/-!
# Programs for the symbolic ordinary values of token lists

Lemma 43.1, computing the list, and Theorem 45.2. The words on data of word tokens
(`wtk_computable`), the operations of the algebra of symbolic ordinary values (`idOp_computable`,
...), one step of its stack fold (`ostepC`, equal to `TAlg.ostep`, and `ostepC_computable`), and the
symbolic value of the tokens of a diagram (`otok_computable`) are computable.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal.Prog

/-- Words on data. -/
abbrev wdT : Ty := .prod (.list .nat) .nat
/-- Typed symbolic values on data. -/
abbrev svdT : Ty := .prod wdT (.prod wdT smT)
/-- Optional typed symbolic values on data. -/
abbrev vdT : Ty := .option svdT
/-- The parameters of the algebra: dimension, typed generators, symbolic generator table. -/
abbrev parT : Ty := .prod .nat (.prod (.list genT) (.list smT))

example : wdT.denote = WD := rfl
example : vdT.denote = VD := rfl

/-- `eD` is primitive recursive as a function of the tuple of its arguments. -/
theorem eD_primrec : Primrec fun _ : ℕ => eD := Primrec.const _

/-- `lD` is primitive recursive as a function of the tuple of its arguments. -/
theorem lD_primrec : Primrec fun x : ℕ × ℕ => lD x.1 x.2 :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2))
    (Primrec.pair (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const [])) Primrec.fst) (Primrec.const ([0], 1))).of_eq fun _ => rfl

/-- `nD` is primitive recursive as a function of the tuple of its arguments. -/
theorem nD_primrec : Primrec fun x : ℕ × (WD × WD) => nD x.2.1 x.2.2 :=
  (Primrec.pair (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const [1]))
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq fun _ => rfl

/-- **Words on data of word tokens are computable.** -/
theorem wtk_computable : Computable fun x : ℕ × List ℕ => wtk x.1 x.2 :=
  (Prog.acata_computable (P := .nat) (B := wdT) (fun _ => eD) eD_primrec.to_comp
    (fun x => lD x.1 x.2) lD_primrec.to_comp (fun x => nD x.2.1 x.2.2) nD_primrec.to_comp).of_eq
    fun _ => rfl

/-- `wtk` in a program. -/
def wtkE {Γ : List Ty} (n : Expr Γ .nat) (u : Expr Γ (.list .nat)) : Expr Γ wdT :=
  .comp (σ := .prod .nat (.list .nat)) (τ := wdT) _ wtk_computable (.pair n u)

/-- The program `wtkE` evaluates to `wtk (n.eval env) (u.eval env)`. -/
@[simp] theorem eval_wtkE {Γ : List Ty} (env : Env Γ) (n : Expr Γ .nat) (u : Expr Γ (.list .nat)) :
    (wtkE n u).eval env = wtk (n.eval env) (u.eval env) := rfl

/-- `nD` in a program. -/
def nDE {Γ : List Ty} (a b : Expr Γ wdT) : Expr Γ wdT :=
  .pair (append (append (fst a) (fst b)) (cons (.const 1) nil)) (natMul (snd a) (snd b))

/-- The program `nDE` evaluates to `nD (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_nDE {Γ : List Ty} (env : Env Γ) (a b : Expr Γ wdT) :
    (nDE a b).eval env = nD (a.eval env) (b.eval env) := by
  simp [nDE, nD]

/-! ### The operations -/

/-- The algebra at given parameters. -/
abbrev OA (x : parT.denote) : TAlg WD VD := oAlg x.1 x.2.1 x.2.2

/-- The identity value operation is computable. -/
theorem idOp_computable : TComputable (.prod parT wdT) vdT fun x => (OA x.1).idT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (snd v0) (idSE (snd (snd v0)))))) rfl _ fun x => by
    simp [oAlg]

/-- The composite value operation is computable. -/
theorem compOp_computable : TComputable (.prod parT (.prod vdT vdT)) vdT
    fun x => (OA x.1).compT x.2.1 x.2.2 :=
  tcomp_of (.optCase (fst (snd v0)) (.const none) (.optCase (snd (snd v1)) (.const none)
    (.cond (tokEqE (fst (fst (snd v1))) (fst (fst v0)))
      (some (.pair (fst v1) (.pair (fst (snd v0))
        (mulSE (snd (fst (snd v0))) (snd (fst (snd v1))) (snd (fst v1)) (snd (snd v0)) (snd (snd v1))))))
      (.const none)))) rfl _ fun x => by
    obtain ⟨P, F, G⟩ := x
    rcases F with _ | ⟨U, V, F⟩ <;> rcases G with _ | ⟨V', W, G⟩
    · rfl
    · rfl
    · rfl
    · by_cases h : V.1 = V'.1 <;> simp [oAlg, h]

/-- The tensor value operation is computable. -/
theorem tensOp_computable : TComputable (.prod parT (.prod vdT vdT)) vdT
    fun x => (OA x.1).tensT x.2.1 x.2.2 :=
  tcomp_of (.optCase (fst (snd v0)) (.const none) (.optCase (snd (snd v1)) (.const none)
    (some (.pair (nDE (fst v1) (fst v0)) (.pair (nDE (fst (snd v1)) (fst (snd v0)))
      (kronSE (snd (fst (snd v1))) (snd (fst v1)) (snd (fst (snd v0))) (snd (fst v0))
        (snd (snd v1)) (snd (snd v0)))))))) rfl _ fun x => by
    obtain ⟨P, F, G⟩ := x
    rcases F with _ | ⟨U, V, F⟩ <;> rcases G with _ | ⟨U', V', G⟩
    · rfl
    · rfl
    · rfl
    · simp [oAlg]

/-- The adjoint value operation is computable. -/
theorem adjOp_computable : TComputable (.prod parT vdT) vdT fun x => (OA x.1).adjT x.2 :=
  tcomp_of (.optCase (snd v0) (.const none)
    (some (.pair (fst (snd v0)) (.pair (fst v0) (adjSE (snd (fst (snd v0))) (snd (fst v0)) (snd (snd v0)))))))
    rfl _ fun x => by
    obtain ⟨P, F⟩ := x
    rcases F with _ | ⟨U, V, F⟩
    · rfl
    · simp [oAlg]

/-- Arguments of the associators. -/
abbrev w3T : Ty := .prod parT (.prod wdT (.prod wdT wdT))

/-- The associator value operation is computable. -/
theorem assocOp_computable : TComputable w3T vdT fun x => (OA x.1).assocT x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (some (.pair (nDE (nDE (fst (snd v0)) (fst (snd (snd v0)))) (snd (snd (snd v0))))
    (.pair (nDE (fst (snd v0)) (nDE (fst (snd (snd v0))) (snd (snd (snd v0)))))
      (idSE (natMul (snd (fst (snd v0))) (natMul (snd (fst (snd (snd v0)))) (snd (snd (snd (snd v0))))))))))
    rfl _ fun x => by simp [oAlg]

/-- The inverse associator value operation is computable. -/
theorem assocIOp_computable : TComputable w3T vdT fun x => (OA x.1).assocIT x.2.1 x.2.2.1 x.2.2.2 :=
  tcomp_of (some (.pair (nDE (fst (snd v0)) (nDE (fst (snd (snd v0))) (snd (snd (snd v0)))))
    (.pair (nDE (nDE (fst (snd v0)) (fst (snd (snd v0)))) (snd (snd (snd v0))))
      (idSE (natMul (snd (fst (snd v0))) (natMul (snd (fst (snd (snd v0)))) (snd (snd (snd (snd v0))))))))))
    rfl _ fun x => by simp [oAlg]

/-- The left unitor value operation is computable. -/
theorem luOp_computable : TComputable (.prod parT wdT) vdT fun x => (OA x.1).luT x.2 :=
  tcomp_of (some (.pair (nDE (.const eD) (snd v0)) (.pair (snd v0) (idSE (snd (snd v0))))))
    rfl _ fun x => by simp [oAlg]

/-- The inverse left unitor value operation is computable. -/
theorem luIOp_computable : TComputable (.prod parT wdT) vdT fun x => (OA x.1).luIT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (nDE (.const eD) (snd v0)) (idSE (snd (snd v0))))))
    rfl _ fun x => by simp [oAlg]

/-- The right unitor value operation is computable. -/
theorem ruOp_computable : TComputable (.prod parT wdT) vdT fun x => (OA x.1).ruT x.2 :=
  tcomp_of (some (.pair (nDE (snd v0) (.const eD)) (.pair (snd v0) (idSE (snd (snd v0))))))
    rfl _ fun x => by simp [oAlg]

/-- The inverse right unitor value operation is computable. -/
theorem ruIOp_computable : TComputable (.prod parT wdT) vdT fun x => (OA x.1).ruIT x.2 :=
  tcomp_of (some (.pair (snd v0) (.pair (nDE (snd v0) (.const eD)) (idSE (snd (snd v0))))))
    rfl _ fun x => by simp [oAlg]

/-- The generator value operation is computable. -/
theorem genOp_computable : TComputable (.prod parT .nat) vdT fun x => (OA x.1).genT x.2 :=
  tcomp_of (.cond (natLt (snd v0) (length (fst (snd (fst v0)))))
    (some (.pair (wtkE (fst (fst v0)) (fst (getD (fst (snd (fst v0))) (snd v0) ([], [], 0))))
      (.pair (wtkE (fst (fst v0)) (fst (snd (getD (fst (snd (fst v0))) (snd v0) ([], [], 0)))))
        (getD (snd (snd (fst v0))) (snd v0) []))))
    (.const none)) rfl _ fun x => by
    by_cases h : x.2 < x.1.2.1.length <;> simp [oAlg, h]

/-! ### One step of the stack fold -/

/-- The operation of an odd token, written as the program below evaluates. -/
def ostepE (x : parT.denote) (o : ℕ) (ws : List WD) (ts : List VD) : Option (List WD × List VD) :=
  bif decide (o = 0) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun W ws' => some (ws', (OA x).idT W :: ts)
  else bif decide (o = 1) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ts none
    fun g ts' => List.casesOn (motive := fun _ => Option (List WD × List VD)) ts' none
      fun f ts'' => some (ws, (OA x).compT f g :: ts'')
  else bif decide (o = 2) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ts none
    fun g ts' => List.casesOn (motive := fun _ => Option (List WD × List VD)) ts' none
      fun f ts'' => some (ws, (OA x).tensT f g :: ts'')
  else bif decide (o = 3) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ts none
    fun f ts' => some (ws, (OA x).adjT f :: ts')
  else bif decide (o = 4) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun W ws1 => List.casesOn (motive := fun _ => Option (List WD × List VD)) ws1 none
      fun V ws2 => List.casesOn (motive := fun _ => Option (List WD × List VD)) ws2 none
        fun U ws3 => some (ws3, (OA x).assocT U V W :: ts)
  else bif decide (o = 5) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun W ws1 => List.casesOn (motive := fun _ => Option (List WD × List VD)) ws1 none
      fun V ws2 => List.casesOn (motive := fun _ => Option (List WD × List VD)) ws2 none
        fun U ws3 => some (ws3, (OA x).assocIT U V W :: ts)
  else bif decide (o = 6) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun U ws' => some (ws', (OA x).luT U :: ts)
  else bif decide (o = 7) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun U ws' => some (ws', (OA x).luIT U :: ts)
  else bif decide (o = 8) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun U ws' => some (ws', (OA x).ruT U :: ts)
  else bif decide (o = 9) then List.casesOn (motive := fun _ => Option (List WD × List VD)) ws none
    fun U ws' => some (ws', (OA x).ruIT U :: ts)
  else some (ws, (OA x).genT (o - 10) :: ts)

/-- The explicit value step is the step of the value algebra. -/
theorem ostepE_eq (x : parT.denote) (o : ℕ) (ws : List WD) (ts : List VD) :
    ostepE x o ws ts = (OA x).ostep o ws ts := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;>
    rcases ws with _ | ⟨W, _ | ⟨V, _ | ⟨U, ws⟩⟩⟩ <;> rcases ts with _ | ⟨g, _ | ⟨f, ts⟩⟩ <;> rfl

/-- Variable `9`. -/
abbrev z9 {Γ : List Ty} {a b c d e f g h i τ : Ty} : Expr (a :: b :: c :: d :: e :: f :: g :: h :: i :: τ :: Γ) τ :=
  .var (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))

/-- Arguments of the odd step: operation, word stack, value stack, parameters. -/
abbrev oArgs : List Ty := [.nat, .list wdT, .list vdT, parT]

/-- The program of the odd step. -/
def ostepP : Expr oArgs (.option (.prod (.list wdT) (.list vdT))) :=
  .cond (natEq v0 (.const 0))
    (.listCase v1 (.const none) (some (.pair v1 (cons (.comp (σ := .prod parT wdT) (τ := vdT) _
      idOp_computable (.pair y5 v0)) y4))))
  (.cond (natEq v0 (.const 1))
    (.listCase v2 (.const none) (.listCase v1 (.const none)
      (some (.pair y5 (cons (.comp (σ := .prod parT (.prod vdT vdT)) (τ := vdT) _ compOp_computable
        (.pair y7 (.pair v0 v2))) v1)))))
  (.cond (natEq v0 (.const 2))
    (.listCase v2 (.const none) (.listCase v1 (.const none)
      (some (.pair y5 (cons (.comp (σ := .prod parT (.prod vdT vdT)) (τ := vdT) _ tensOp_computable
        (.pair y7 (.pair v0 v2))) v1)))))
  (.cond (natEq v0 (.const 3))
    (.listCase v2 (.const none) (some (.pair v3 (cons (.comp (σ := .prod parT vdT) (τ := vdT) _
      adjOp_computable (.pair y5 v0)) v1))))
  (.cond (natEq v0 (.const 4))
    (.listCase v1 (.const none) (.listCase v1 (.const none) (.listCase v1 (.const none)
      (some (.pair v1 (cons (.comp (σ := w3T) (τ := vdT) _ assocOp_computable
        (.pair z9 (.pair v0 (.pair v2 y4)))) y8))))))
  (.cond (natEq v0 (.const 5))
    (.listCase v1 (.const none) (.listCase v1 (.const none) (.listCase v1 (.const none)
      (some (.pair v1 (cons (.comp (σ := w3T) (τ := vdT) _ assocIOp_computable
        (.pair z9 (.pair v0 (.pair v2 y4)))) y8))))))
  (.cond (natEq v0 (.const 6))
    (.listCase v1 (.const none) (some (.pair v1 (cons (.comp (σ := .prod parT wdT) (τ := vdT) _
      luOp_computable (.pair y5 v0)) y4))))
  (.cond (natEq v0 (.const 7))
    (.listCase v1 (.const none) (some (.pair v1 (cons (.comp (σ := .prod parT wdT) (τ := vdT) _
      luIOp_computable (.pair y5 v0)) y4))))
  (.cond (natEq v0 (.const 8))
    (.listCase v1 (.const none) (some (.pair v1 (cons (.comp (σ := .prod parT wdT) (τ := vdT) _
      ruOp_computable (.pair y5 v0)) y4))))
  (.cond (natEq v0 (.const 9))
    (.listCase v1 (.const none) (some (.pair v1 (cons (.comp (σ := .prod parT wdT) (τ := vdT) _
      ruIOp_computable (.pair y5 v0)) y4))))
    (some (.pair v1 (cons (.comp (σ := .prod parT .nat) (τ := vdT) _ genOp_computable
      (.pair v3 (natSub v0 (.const 10)))) v2))))))))))))

/-- The program `ostepP` evaluates to `ostepE x o ws ts`. -/
theorem eval_ostepP (o : ℕ) (ws : List WD) (ts : List VD) (x : parT.denote) :
    ostepP.eval (o, ws, ts, x, ()) = ostepE x o ws ts := rfl

/-- The step of the stack fold of the algebra at given parameters. -/
abbrev stepO (x : parT.denote) := (OA x).step eD (lD x.1) nD

/-- The program step `stepO` alternates the word step and the value step on even and odd counters. -/
theorem step_eq (x : parT.denote) (st : Option (List WD × List VD)) (t : ℕ) :
    stepO x st t = st.bind fun p => bif decide (t % 2 = 0) then
      (Prog.astep eD (lD x.1) nD (some p.1) (t / 2)).map fun ws' => (ws', p.2)
    else ostepE x ((t - 1) / 2) p.1 p.2 := by
  rcases st with _ | ⟨ws, ts⟩
  · rfl
  · simp only [Option.bind_some, TAlg.step, ostepE_eq]
    by_cases h : t % 2 = 0 <;> simp [h]

/-- `Prog.astep` is computable as a function of the tuple of its arguments. -/
theorem astepD_computable : Computable fun x : ℕ × (Option (List WD) × ℕ) =>
    Prog.astep eD (lD x.1) nD x.2.1 x.2.2 :=
  (Prog.astepP_computable (P := .nat) (B := wdT) (fun _ => eD) eD_primrec.to_comp
    (fun x => lD x.1 x.2) lD_primrec.to_comp (fun x => nD x.2.1 x.2.2) nD_primrec.to_comp).of_eq
    fun _ => rfl

/-- The language type of stacks of the ordinary evaluation. -/
abbrev stkT : Ty := .prod (.list wdT) (.list vdT)

/-- The program of one step. -/
def stepP : Expr [.prod parT (.prod (.option stkT) .nat)] (.option stkT) :=
  .optCase (fst (snd v0)) (.const none)
    (.cond (natEq (natModE (snd (snd v1)) (.const 2)) (.const 0))
      (.optCase (.comp (σ := .prod .nat (.prod (.option (.list wdT)) .nat)) (τ := .option (.list wdT)) _
          astepD_computable (.pair (fst (fst v1)) (.pair (some (fst v0)) (natDiv (snd (snd v1)) (.const 2)))))
        (.const none) (some (.pair v0 (snd v1))))
      (.comp (σ := Ty.env oArgs) (τ := .option stkT) ostepP.eval (computable_eval ostepP rfl)
        (.pair (natDiv (natSub (snd (snd v1)) (.const 1)) (.const 2))
          (.pair (fst v0) (.pair (snd v0) (.pair (fst v1) (.const ())))))))

/-- The program `stepP` evaluates to `stepO x.1 x.2.1 x.2.2`. -/
theorem eval_stepP (x : (Ty.prod parT (.prod (.option stkT) .nat)).denote) :
    stepP.eval (x, ()) = stepO x.1 x.2.1 x.2.2 := by
  obtain ⟨P, st, t⟩ := x
  rw [step_eq]
  rcases st with _ | ⟨ws, ts⟩
  · rfl
  · simp only [Option.bind_some]
    by_cases h : t % 2 = 0
    · have e : (bif decide (t % 2 = 0) then Option.map (fun ws' => (ws', ts))
          (Prog.astep eD (lD P.1) nD (some ws) (t / 2)) else ostepE P ((t - 1) / 2) ws ts) =
          Option.map (fun ws' => (ws', ts)) (Prog.astep eD (lD P.1) nD (some ws) (t / 2)) := by
        simp [h]
      rw [e]
      change (bif decide (t % 2 = 0) then
        Option.casesOn (Prog.astep eD (lD P.1) nD (some ws) (t / 2)) none (fun ws' => some (ws', ts))
        else ostepE P ((t - 1) / 2) ws ts) = _
      simp only [h, decide_true, Bool.cond_true]
      cases Prog.astep eD (lD P.1) nD (some ws) (t / 2) <;> rfl
    · have e : (bif decide (t % 2 = 0) then Option.map (fun ws' => (ws', ts))
          (Prog.astep eD (lD P.1) nD (some ws) (t / 2)) else ostepE P ((t - 1) / 2) ws ts) =
          ostepE P ((t - 1) / 2) ws ts := by
        simp [h]
      rw [e]
      change (bif decide (t % 2 = 0) then
        Option.casesOn (Prog.astep eD (lD P.1) nD (some ws) (t / 2)) none (fun ws' => some (ws', ts))
        else ostepE P ((t - 1) / 2) ws ts) = _
      simp [h]

/-- The value step is computable. -/
theorem stepO_computable : TComputable (.prod parT (.prod (.option stkT) .nat)) (.option stkT)
    fun x => stepO x.1 x.2.1 x.2.2 :=
  tcomp_of stepP rfl _ eval_stepP

/-- The program of the symbolic value of the tokens of a diagram. -/
def otokP : Expr [.prod parT (.list .nat)] vdT :=
  .optCase (.fold (snd v0) (.const (Option.some (([] : List WD), ([] : List VD))))
      (.comp (σ := .prod parT (.prod (.option stkT) .nat)) (τ := .option stkT) _ stepO_computable
        (.pair (fst v2) (.pair v1 v0))))
    (.const none)
    (.listCase (fst v0) (.listCase (snd v0) (.const none) (.listCase v1 v0 (.const none))) (.const none))

/-- The program `otokP` evaluates to `otok x.1.1 x.1.2.1 x.1.2.2 x.2`. -/
theorem eval_otokP (x : (Ty.prod parT (.list .nat)).denote) :
    otokP.eval (x, ()) = otok x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  obtain ⟨P, l⟩ := x
  unfold otok TAlg.decA
  change (fun F : Option stkT.denote => Option.casesOn (motive := fun _ => vdT.denote) F none
      fun st => List.casesOn (motive := fun _ => vdT.denote) st.1
        (List.casesOn (motive := fun _ => vdT.denote) st.2 none fun x xs =>
          List.casesOn (motive := fun _ => vdT.denote) xs x fun _ _ => none) fun _ _ => none)
    (l.foldl (fun acc t => stepO P acc t) (Option.some ([], []))) = _
  generalize l.foldl (fun acc t => stepO P acc t) (Option.some ([], [])) = F
  rcases F with _ | ⟨_ | ⟨w, ws⟩, _ | ⟨b, _ | ⟨b', bs⟩⟩⟩ <;> rfl

/-- **The symbolic value of the tokens of a diagram is computable.** -/
theorem otok_computable : TComputable (.prod parT (.list .nat)) vdT fun x => otok x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  tcomp_of otokP rfl _ eval_otokP

end SymPlGH.Decision.Compile.Bal.Univ
