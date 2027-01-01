module

public import SymPlGH.Algorithm.Language.Core

/-!
# Every program is computable

The one theorem of the embedded language (proof of record
Lemma 45.3, which uses only that the finitely many
tests are effective and that each search terminates):

* `Expr.partrec_peval`: every program denotes a partial recursive function
  of its environment;
* `Expr.primrec_eval`: a program without unbounded search and with only
  primitive recursive primitives (`isPrim`) denotes a primitive recursive
  function;
* `Expr.computable_eval`: a program without unbounded search and partial
  primitives (`isTotal`) denotes a computable function, and its partial
  denotation is the total one (`Expr.peval_eq_some`);
* the transfer lemmas `computable_of_eval`, `computable_closed`,
  `computable_of_peval` turn a program into `Computable f` for a function `f`
  between arbitrary `Primcodable` types.

Writing an algorithm as a program therefore yields its computability with no
further lemma; its correctness is an ordinary statement about `Expr.eval`.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Language

open Computable

section PartialCombinators

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-- Sum case analysis with two partial branches. -/
theorem partrec_sumCasesOn {f : α → β ⊕ γ} {g : α → β →. σ} {h : α → γ →. σ}
    (hf : Computable f) (hg : Partrec₂ g) (hh : Partrec₂ h) :
    Partrec fun a => Sum.casesOn (motive := fun _ => Part σ) (f a) (g a) (h a) := by
  let r : α → Part (β ⊕ σ) := fun a =>
    Sum.casesOn (motive := fun _ => Part (β ⊕ σ)) (f a) (fun b => Part.some (Sum.inl b))
      fun c => (h a c).map Sum.inr
  have hr : Partrec r :=
    Partrec.sumCasesOn_right hf (sumInl.comp snd).to₂ (hh.map (sumInr.comp snd).to₂)
  have hs : Partrec fun p : α × (β ⊕ σ) =>
      Sum.casesOn (motive := fun _ => Part σ) p.2 (g p.1) fun s => Part.some s :=
    Partrec.sumCasesOn_left snd (hg.comp (fst.comp fst) snd).to₂ snd.to₂
  refine (hr.bind hs.to₂).of_eq fun a => ?_
  simp only [r]
  rcases f a with b | c
  · simp
  · simp only [Part.bind_map]
    exact Part.bind_some_right _

/-- Boolean conditional with two partial branches. -/
theorem partrec_cond {c : α → Bool} {f g : α →. σ} (hc : Computable c) (hf : Partrec f)
    (hg : Partrec g) : Partrec fun a => bif c a then f a else g a := by
  have hs : Computable fun a => bif c a then (Sum.inl () : Unit ⊕ Unit) else Sum.inr () :=
    Computable.cond hc (const _) (const _)
  refine (partrec_sumCasesOn hs (hf.comp fst).to₂ (hg.comp fst).to₂).of_eq fun a => ?_
  cases c a <;> rfl

/-- Option case analysis with two partial branches. -/
theorem partrec_optionCasesOn {o : α → Option β} {f : α →. σ} {g : α → β →. σ}
    (ho : Computable o) (hf : Partrec f) (hg : Partrec₂ g) :
    Partrec fun a => Option.casesOn (motive := fun _ => Part σ) (o a) (f a) (g a) := by
  have hs : Computable fun a =>
      (Option.casesOn (o a) (Sum.inl ()) Sum.inr : Unit ⊕ β) :=
    Computable.option_casesOn ho (const _) (sumInr.comp snd).to₂
  refine (partrec_sumCasesOn hs (hf.comp fst).to₂ hg).of_eq fun a => ?_
  cases o a <;> rfl

/-- List case analysis with two partial branches. -/
theorem partrec_listCasesOn {l : α → List β} {f : α →. σ} {g : α → β × List β →. σ}
    (hl : Computable l) (hf : Partrec f) (hg : Partrec₂ g) :
    Partrec fun a =>
      List.casesOn (motive := fun _ => Part σ) (l a) (f a) fun x xs => g a (x, xs) := by
  have hs : Computable fun a =>
      (List.casesOn (l a) (Sum.inl ()) fun x xs => Sum.inr (x, xs) : Unit ⊕ (β × List β)) :=
    (Primrec.list_casesOn Primrec.id (Primrec.const _)
      (Primrec.sumInr.comp Primrec.snd).to₂).to_comp.comp hl
  refine (partrec_sumCasesOn hs (hf.comp fst).to₂ hg).of_eq fun a => ?_
  cases l a <;> rfl

omit [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ] in
/-- The partial left fold over a concatenation is the fold over the first list followed by the fold
    over the second. -/
theorem pfoldl_append (step : β → σ → Part σ) (b : σ) (xs ys : List β) :
    pfoldl step b (xs ++ ys) = (pfoldl step b xs).bind fun b' => pfoldl step b' ys := by
  induction xs generalizing b with
  | nil => simp [pfoldl]
  | cons x xs ih => simp [pfoldl, ih, Part.bind_assoc]

omit [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ] in
/-- The step of a partial fold by list indexing. -/
theorem pfoldl_take_succ (step : β → σ → Part σ) (b : σ) (l : List β) (n : ℕ) :
    pfoldl step b (l.take (n + 1)) = (pfoldl step b (l.take n)).bind fun acc =>
      Option.casesOn (motive := fun _ => Part σ) l[n]? (Part.some acc) fun x => step x acc := by
  rw [List.take_add_one, pfoldl_append]
  congr 1
  funext acc
  cases l[n]? with
  | none => rfl
  | some x => simp [pfoldl]

/-- A left fold with a partial step is partial recursive. -/
theorem partrec_pfoldl {f : α → List β} {g : α → σ} {h : α → β × σ →. σ}
    (hf : Computable f) (hg : Computable g) (hh : Partrec₂ h) :
    Partrec fun a => pfoldl (fun x acc => h a (x, acc)) (g a) (f a) := by
  have hH : Partrec₂ fun (a : α) (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => Part σ) ((f a)[p.1]?) (Part.some p.2)
        fun x => h a (x, p.2) :=
    Partrec.optionCasesOn_right (list_getElem?.comp (hf.comp fst) (fst.comp snd))
      (snd.comp snd) (hh.comp (fst.comp fst) (snd.pair (snd.comp (snd.comp fst)))).to₂
  have hg' : Partrec fun a => Part.some (g a) := hg.partrec
  have key : ∀ a n, Nat.rec (motive := fun _ => Part σ) (Part.some (g a))
      (fun y IH => IH.bind fun acc =>
        Option.casesOn (motive := fun _ => Part σ) ((f a)[y]?) (Part.some acc)
          fun x => h a (x, acc)) n =
      pfoldl (fun x acc => h a (x, acc)) (g a) ((f a).take n) := by
    intro a n
    induction n with
    | zero => simp [pfoldl]
    | succ n ih => rw [pfoldl_take_succ, ← ih]
  refine (Partrec.nat_rec (list_length.comp hf) hg' hH).of_eq fun a => ?_
  exact (key a _).trans (by rw [List.take_length])

end PartialCombinators

namespace Expr

/-- Reading a variable from an environment is primitive recursive. -/
theorem primrec_get {Γ : List Ty} {τ : Ty} (i : Mem Γ τ) : Primrec i.get := by
  induction i with
  | here => exact Primrec.fst
  | there j ih => exact ih.comp Primrec.snd

/-- Programs in the primitive recursive fragment denote primitive recursive
functions. -/
theorem primrec_eval {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (h : e.isPrim = true) :
    Primrec e.eval := by
  induction e with
  | var i => exact primrec_get i
  | const v => exact Primrec.const v
  | prim f hf a iha => exact hf.comp (iha h)
  | comp => simp [isPrim] at h
  | part => simp [isPrim] at h
  | rfind => simp [isPrim] at h
  | pair a b iha ihb =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact (iha h.1).pair (ihb h.2)
  | let_ a b iha ihb =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact (ihb h.2).comp ((iha h.1).pair Primrec.id)
  | cond c t e ihc iht ihe =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact Primrec.cond (ihc h.1.1) (iht h.1.2) (ihe h.2)
  | optCase o n s iho ihn ihs =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact Primrec.option_casesOn (iho h.1.1) (ihn h.1.2)
        ((ihs h.2).comp (Primrec.snd.pair Primrec.fst)).to₂
  | listCase l n c ihl ihn ihc =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact Primrec.list_casesOn (ihl h.1.1) (ihn h.1.2)
        ((ihc h.2).comp ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))).to₂
  | natRec n z s ihn ihz ihs =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact Primrec.nat_rec' (ihn h.1.1) (ihz h.1.2)
        ((ihs h.2).comp ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))).to₂
  | fold l z s ihl ihz ihs =>
      simp only [isPrim, Bool.and_eq_true] at h
      exact Primrec.list_foldl (ihl h.1.1) (ihz h.1.2)
        ((ihs h.2).comp ((Primrec.snd.comp Primrec.snd).pair
          ((Primrec.fst.comp Primrec.snd).pair Primrec.fst))).to₂

/-- Every program denotes a partial recursive function. -/
theorem partrec_peval {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) : Partrec e.peval := by
  induction e with
  | var i => exact (primrec_get i).to_comp.partrec
  | const v => exact (Computable.const v).partrec
  | prim f hf a iha => exact iha.map (hf.to_comp.comp snd).to₂
  | comp f hf a iha => exact iha.map (hf.comp snd).to₂
  | part f hf a iha => exact iha.bind (hf.comp snd).to₂
  | pair a b iha ihb =>
      exact iha.bind ((ihb.comp fst).map ((snd.comp fst).pair snd).to₂).to₂
  | let_ a b iha ihb => exact iha.bind (ihb.comp (snd.pair fst)).to₂
  | cond c t e ihc iht ihe =>
      exact ihc.bind (partrec_cond snd (iht.comp fst) (ihe.comp fst)).to₂
  | optCase o n s iho ihn ihs =>
      exact iho.bind (partrec_optionCasesOn snd (ihn.comp fst)
        (ihs.comp (snd.pair (fst.comp fst))).to₂).to₂
  | listCase l n c ihl ihn ihc =>
      exact ihl.bind (partrec_listCasesOn snd (ihn.comp fst)
        (ihc.comp ((fst.comp snd).pair ((snd.comp snd).pair (fst.comp fst)))).to₂).to₂
  | @natRec Γ τ n z s ihn ihz ihs =>
      have hstep : Partrec₂ fun (p : Env Γ × ℕ) (q : ℕ × τ.denote) =>
          s.peval (q.1, q.2, p.1) :=
        (ihs.comp ((fst.comp snd).pair ((snd.comp snd).pair (fst.comp fst)))).to₂
      exact ihn.bind (Partrec.nat_rec snd (ihz.comp fst) hstep).to₂
  | @fold Γ σ τ l z s ihl ihz ihs =>
      have hstep : Partrec₂ fun (p : (Env Γ × List σ.denote) × τ.denote)
          (q : σ.denote × τ.denote) => s.peval (q.1, q.2, p.1.1) :=
        (ihs.comp ((fst.comp snd).pair ((snd.comp snd).pair
          (fst.comp (fst.comp fst))))).to₂
      have hfold := partrec_pfoldl (snd.comp fst) snd hstep
      exact ihl.bind (Partrec.bind (ihz.comp fst) hfold.to₂).to₂
  | rfind p ihp => exact Partrec.rfind (ihp.comp (snd.pair fst)).to₂

/-- A partial fold whose steps all succeed returns the total fold. -/
theorem pfoldl_some {α' σ' : Type} (step : α' → σ' →. σ') (f : α' → σ' → σ')
    (hstep : ∀ x b, step x b = Part.some (f x b)) (b : σ') (xs : List α') :
    pfoldl step b xs = Part.some (xs.foldl (fun acc x => f x acc) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [pfoldl, hstep, ih]

/-- On total programs the partial denotation is the total one. -/
theorem peval_eq_some {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (h : e.isTotal = true) :
    ∀ env, e.peval env = Part.some (e.eval env) := by
  induction e with
  | var i => intro _; rfl
  | const v => intro _; rfl
  | prim f hf a iha => intro env; simp [peval, eval, iha h env]
  | comp f hf a iha => intro env; simp [peval, eval, iha h env]
  | part => simp [isTotal] at h
  | rfind => simp [isTotal] at h
  | pair a b iha ihb =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env; simp [peval, eval, iha h.1 env, ihb h.2 env]
  | let_ a b iha ihb =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env; simp [peval, eval, iha h.1 env, ihb h.2]
  | cond c t e ihc iht ihe =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env
      simp only [peval, eval, ihc h.1.1 env, Part.bind_some]
      cases c.eval env
      · exact ihe h.2 env
      · exact iht h.1.2 env
  | optCase o n s iho ihn ihs =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env
      simp only [peval, eval, iho h.1.1 env, Part.bind_some]
      cases o.eval env
      · exact ihn h.1.2 env
      · exact ihs h.2 _
  | listCase l n c ihl ihn ihc =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env
      simp only [peval, eval, ihl h.1.1 env, Part.bind_some]
      cases l.eval env
      · exact ihn h.1.2 env
      · exact ihc h.2 _
  | natRec n z s ihn ihz ihs =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env
      simp only [peval, eval, ihn h.1.1 env, Part.bind_some]
      induction n.eval env with
      | zero => exact ihz h.1.2 env
      | succ k ih => simp only [ih, Part.bind_some]; exact ihs h.2 _
  | fold l z s ihl ihz ihs =>
      simp only [isTotal, Bool.and_eq_true] at h
      intro env
      simp only [peval, eval, ihl h.1.1 env, ihz h.1.2 env, Part.bind_some]
      exact pfoldl_some _ _ (fun x acc => ihs h.2 (x, acc, env)) _ _

/-- Programs in the total fragment denote computable functions. -/
theorem computable_eval {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (h : e.isTotal = true) :
    Computable e.eval :=
  (partrec_peval e).of_eq_tot fun env => by
    rw [peval_eq_some e h env]
    exact Part.mem_some _

end Expr

section Transfer

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- A closed one-argument total program is computable as a function on the
values of its input type.  For a concrete code type `σ`, `σ.denote` is the
Lean type itself (for instance `MatrixCode`) with its standard instance. -/
theorem computable_closed {σ τ : Ty} (e : Expr [σ] τ) (he : e.isTotal = true) :
    Computable fun x : σ.denote => e.eval (x, ()) :=
  (e.computable_eval he).comp (Computable.id.pair (Computable.const ()))

/-- A closed one-argument primitive recursive program. -/
theorem primrec_closed {σ τ : Ty} (e : Expr [σ] τ) (he : e.isPrim = true) :
    Primrec fun x : σ.denote => e.eval (x, ()) :=
  (e.primrec_eval he).comp (Primrec.id.pair (Primrec.const ()))

/-- Transfer for a program with unbounded search that terminates on the
inputs that arise. -/
theorem computable_of_peval {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (toEnv : α → Env Γ) (hin : Computable toEnv) (fromVal : τ.denote → β)
    (hout : Computable fromVal) {f : α → β}
    (hf : ∀ a, (e.peval (toEnv a)).map fromVal = Part.some (f a)) : Computable f :=
  (((e.partrec_peval).comp hin).map (hout.comp snd).to₂).of_eq_tot fun a => by
    show f a ∈ (e.peval (toEnv a)).map fromVal
    rw [hf a]
    exact Part.mem_some _

end Transfer

end SymPlGH.Algorithm.Language
