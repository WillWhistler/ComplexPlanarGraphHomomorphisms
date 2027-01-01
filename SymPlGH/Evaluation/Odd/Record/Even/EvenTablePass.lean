module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdFold

/-!
# A pass over the nodes adding a table of columns per node

Lemma 14.37. The memo table of
the even evaluator is filled node by node: at every node a table with a column (one entry per block) for every key is
appended, each entry computed by its own program from the tables of the nodes before (`tablePassProgram`). When every entry
weighs at most two more than the entries it reads or a base linear in its input, every state of the pass is
quadratic in the input, and the pass is the fold of its step on every input (`tablePassProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- A table: a column for each of `K` keys. -/
abbrev Tab (T : EvenTables M hsize Λ val) (K : ℕ) := Fin K → Fin M.blocks → T.Entry

/-- The encoding of a table. -/
abbrev tabBits (K : ℕ) : BitEncoding (Tab T K) := finitePiBitEncoding fun _ => colBits T LB

section Pass

variable {C E : Type} (eC : BitEncoding C) (eE : BitEncoding E) (K : ℕ)

/-- The input of a cell: the context, the tables so far, and the entry of the node. -/
abbrev CellIn (C E : Type) (T : EvenTables M hsize Λ val) (K : ℕ) := (C × List (Tab T K)) × E

/-- The encoding of the input of a cell. -/
abbrev cellInBits : BitEncoding (CellIn C E T K) :=
  prodBitEncoding (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) eE

variable (cellP : Fin K → Fin M.blocks → Program (CellIn C E T K) T.Entry (cellInBits T LB eC eE K) (eBits T LB))

/-- **The table of the next node**: one program for every key and block. -/
def nextTabProgram : Program (CellIn C E T K) (Tab T K) (cellInBits T LB eC eE K) (tabBits T LB K) :=
  tableFixedPrograms _ (colBits T LB) fun k => colTableProgram T LB fun col => cellP k col

/-- One step of the pass: the context kept and the table of the next node appended. -/
def passStepP : Program (CellIn C E T K) (C × List (Tab T K)) (cellInBits T LB eC eE K)
    (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) :=
  let s : Program (CellIn C E T K) _ (cellInBits T LB eC eE K) _ := projectFirst _ eE
  ((projectFirst eC _).comp s).fanout (appP ((projectSecond eC _).comp s) (singleProgram (nextTabProgram T LB eC eE K cellP)))

/-- **The step of the pass.** -/
def passModel (c : C) (tabs : List (Tab T K)) (e : E) : List (Tab T K) :=
  tabs ++ [fun k col => (cellP k col).run ((c, tabs), e)]

/-- One step of the pass program keeps the context and adds the table of the node. -/
theorem passStepP_run (c : C) (tabs : List (Tab T K)) (e : E) :
    (passStepP T LB eC eE K cellP).run ((c, tabs), e) = (c, passModel T LB eC eE K cellP c tabs e) := by
  simp only [passStepP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    singleProgram_run, passModel]
  rfl

/-- Folding the step program of the pass keeps the context and folds the pass model. -/
theorem passStepProgram_foldl (c : C) : ∀ (es : List E) (tabs : List (Tab T K)),
    es.foldl (fun s x => (passStepP T LB eC eE K cellP).run (s, x)) (c, tabs) =
      (c, es.foldl (passModel T LB eC eE K cellP c) tabs)
  | [], _ => rfl
  | e :: es, tabs => by
      rw [List.foldl_cons, passStepP_run, passStepProgram_foldl c es, List.foldl_cons]

/-- The constant of the cap of the pass, for cells of weight at most `A` times their input. -/
def passCap (A : ℕ) : ℕ := 64 * ((K + 1) * (M.blocks + 1) * (LB.sizeK + 1) * (A + finK T + 8))

/-- **The pass as a program**: a capped fold with one step per entry. -/
def tablePassProgram (c₀ : C) (A : ℕ) : Program (C × List E) (List (Tab T K)) (prodBitEncoding eC (listBitEncoding eE))
    (listBitEncoding (tabBits T LB K)) :=
  (projectSecond eC _).comp ((boundedFold (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) eE
    (passStepP T LB eC eE K cellP) (c₀, []) (passCap T LB K A) 2).comp
      (((projectFirst eC _).fanout (constant _ (listBitEncoding (tabBits T LB K)) [])).fanout (projectSecond eC _)))

/-! ### The states of the pass are small -/

/-- The weight of every entry of the tables is at most `W`. -/
def TabsW (W : ℕ) (tabs : List (Tab T K)) : Prop := ∀ t ∈ tabs, ∀ k col, ew T LB (t k col) ≤ W

variable {A : ℕ}

/-- Weight growth of the table pass: when every cell adds at most `2` to the larger of the weight of the tables and
`A` times the input size, folding over the nodes adds at most `2` per node. -/
theorem passModel_W (hW : ∀ (c : C) (tabs : List (Tab T K)) (e : E) (W : ℕ), TabsW T LB K W tabs →
      ∀ k col, ew T LB ((cellP k col).run ((c, tabs), e)) ≤ max W (A * (eC.size c + eE.size e + 1)) + 2)
    (c : C) {n : ℕ} (hc : eC.size c ≤ n) :
    ∀ (es : List E), (∀ e ∈ es, eE.size e ≤ n) → ∀ (tabs : List (Tab T K)) (m : ℕ),
      TabsW T LB K (A * (2 * n + 1) + 2 * m) tabs →
        TabsW T LB K (A * (2 * n + 1) + 2 * (m + es.length)) (es.foldl (passModel T LB eC eE K cellP c) tabs)
  | [], _, tabs, m, h => by simpa using h
  | e :: es, hes, tabs, m, h => by
      rw [List.foldl_cons, List.length_cons, show m + (es.length + 1) = (m + 1) + es.length by omega]
      refine passModel_W hW c hc es (fun e' he' => hes e' (List.mem_cons_of_mem e he')) _ (m + 1) ?_
      intro t ht k col
      simp only [passModel, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · have := h t ht k col
        omega
      · have h1 := hW c tabs e _ h k col
        have h2 : A * (eC.size c + eE.size e + 1) ≤ A * (2 * n + 1) :=
          Nat.mul_le_mul_left _ (by have := hes e List.mem_cons_self; omega)
        show ew T LB ((cellP k col).run ((c, tabs), e)) ≤ _
        omega

/-- The pass adds one table per node. -/
theorem length_passModel_foldl (c : C) : ∀ (es : List E) (tabs : List (Tab T K)),
    (es.foldl (passModel T LB eC eE K cellP c) tabs).length = tabs.length + es.length
  | [], _ => rfl
  | e :: es, tabs => by
      rw [List.foldl_cons, length_passModel_foldl c es, List.length_cons]
      simp only [passModel, List.length_append, List.length_singleton]
      omega

/-- The size of a table whose entries weigh at most `W`. -/
theorem tab_size_le {W : ℕ} (t : Tab T K) (ht : ∀ k col, ew T LB (t k col) ≤ W) :
    (tabBits T LB K).size t ≤ 2 * (K * (2 * (M.blocks * (2 * (LB.sizeK * (W + 1)) + finK T + 4) + 1) + 1) + 1) := by
  refine finitePiBitEncoding_size_le (fun _ => colBits T LB) t _ fun k => ?_
  refine (col_size_le T LB (t k)).trans ?_
  have h1 : cw T LB (t k) ≤ W := cw_le T LB fun col => ht k col
  have h2 : LB.sizeK * (cw T LB (t k) + 1) ≤ LB.sizeK * (W + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 := Nat.mul_le_mul_left M.blocks (show 2 * (LB.sizeK * (cw T LB (t k) + 1)) + finK T + 4 ≤
    2 * (LB.sizeK * (W + 1)) + finK T + 4 by omega)
  omega

/-- The arithmetic of the cap of the pass. -/
theorem passCap_arith {n Kk B sK A fK m W cS tS : ℕ} (hm : m ≤ n) (hW : W ≤ A * (2 * n + 1) + 2 * n)
    (hc : cS ≤ n) (ht : tS ≤ 2 * (m * (2 * (Kk * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) + 1) + 1) + 1)) :
    2 * cS + 1 + tS ≤ 64 * ((Kk + 1) * (B + 1) * (sK + 1) * (A + fK + 8)) * (n + 1) ^ 2 := by
  have hW1 : W + 1 ≤ (2 * A + 3) * (n + 1) := by
    have e : (2 * A + 3) * (n + 1) = 2 * (A * n) + 2 * A + 3 * n + 3 := by ring
    have e2 : A * (2 * n + 1) = 2 * (A * n) + A := by ring
    rw [e]; rw [e2] at hW; omega
  have a1 : sK * (W + 1) ≤ (sK + 1) * ((2 * A + 3) * (n + 1)) := Nat.mul_le_mul (Nat.le_succ _) hW1
  have a2 : fK + 4 ≤ (sK + 1) * ((fK + 5) * (n + 1)) := by
    have b1 : fK + 5 ≤ (fK + 5) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have b2 : (fK + 5) * (n + 1) ≤ (sK + 1) * ((fK + 5) * (n + 1)) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have eXY : (sK + 1) * ((2 * A + 3) * (n + 1)) + (sK + 1) * ((fK + 5) * (n + 1)) =
      (sK + 1) * ((2 * A + fK + 8) * (n + 1)) := by ring
  generalize hZ : (sK + 1) * ((2 * A + fK + 8) * (n + 1)) = Z at eXY
  have hZ1 : 1 ≤ Z := by
    rw [← hZ]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have a3 : 2 * (sK * (W + 1)) + fK + 4 ≤ 2 * Z := by omega
  have a4 : B * (2 * (sK * (W + 1)) + fK + 4) ≤ B * (2 * Z) := Nat.mul_le_mul_left _ a3
  have e4 : B * (2 * Z) = 2 * (B * Z) := by ring
  have hcol : 2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) ≤ 4 * (B * Z + Z) := by omega
  generalize hQ1 : B * Z + Z = Q1 at hcol
  have hQ11 : 1 ≤ Q1 := by omega
  have a5 : Kk * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) ≤ Kk * (4 * Q1 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e5 : Kk * (4 * Q1 + 1) = 4 * (Kk * Q1) + Kk := by ring
  have a6 : Kk ≤ Kk * Q1 := Nat.le_mul_of_pos_right _ (by omega)
  have htab : 2 * (Kk * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) + 1) ≤ 10 * (Kk * Q1 + Q1) := by omega
  generalize hQ : Kk * Q1 + Q1 = Q at htab
  have a7 := Nat.mul_le_mul hm (show 2 * (Kk * (2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) + 1) + 1) + 1 ≤
    10 * Q + 1 by omega)
  have e7 : n * (10 * Q + 1) = 10 * (n * Q) + n := by ring
  have eR : 2 * (64 * ((Kk + 1) * (B + 1) * (sK + 1) * (A + fK + 8)) * (n + 1) ^ 2) =
      64 * (n * ((Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + 2 * fK + 16) * (n + 1)))))) +
      64 * ((Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + 2 * fK + 16) * (n + 1))))) := by ring
  have hQle : Q ≤ (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + 2 * fK + 16) * (n + 1)))) := by
    rw [← hQ, ← hQ1, ← hZ]
    have : (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + fK + 8) * (n + 1)))) ≤
        (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + 2 * fK + 16) * (n + 1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))
    have e : Kk * ((sK + 1) * ((2 * A + fK + 8) * (n + 1)) * B + (sK + 1) * ((2 * A + fK + 8) * (n + 1))) +
        (B * ((sK + 1) * ((2 * A + fK + 8) * (n + 1))) + (sK + 1) * ((2 * A + fK + 8) * (n + 1))) =
        (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + fK + 8) * (n + 1)))) := by ring
    calc Kk * (B * ((sK + 1) * ((2 * A + fK + 8) * (n + 1))) + (sK + 1) * ((2 * A + fK + 8) * (n + 1))) +
          (B * ((sK + 1) * ((2 * A + fK + 8) * (n + 1))) + (sK + 1) * ((2 * A + fK + 8) * (n + 1)))
        = (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + fK + 8) * (n + 1)))) := by ring
      _ ≤ _ := this
  generalize hRN : (Kk + 1) * ((B + 1) * ((sK + 1) * ((2 * A + 2 * fK + 16) * (n + 1)))) = RN at eR hQle
  have hnQ : n * Q ≤ n * RN := Nat.mul_le_mul_left _ hQle
  have hRN1 : 1 ≤ RN := by omega
  have hnRN : n ≤ n * RN := Nat.le_mul_of_pos_right _ hRN1
  omega

/-- **The pass as a program is the fold of its step** on every input, when every entry weighs at most two more than
the entries it reads or than `A` times its input. -/
theorem tablePassProgram_run (c₀ : C)
    (hW : ∀ (c : C) (tabs : List (Tab T K)) (e : E) (W : ℕ), TabsW T LB K W tabs →
      ∀ k col, ew T LB ((cellP k col).run ((c, tabs), e)) ≤ max W (A * (eC.size c + eE.size e + 1)) + 2)
    (c : C) (es : List E) :
    (tablePassProgram T LB eC eE K cellP c₀ A).run (c, es) = es.foldl (passModel T LB eC eE K cellP c) [] := by
  have e1 : (tablePassProgram T LB eC eE K cellP c₀ A).run (c, es) =
      ((boundedFold (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) eE (passStepP T LB eC eE K cellP)
        (c₀, []) (passCap T LB K A) 2).run ((c, []), es)).2 := rfl
  rw [e1, boundedFold_run, passStepProgram_foldl]
  intro consumed remaining hsplit
  set n := (prodBitEncoding (prodBitEncoding eC (listBitEncoding (tabBits T LB K))) (listBitEncoding eE)).size
    ((c, []), es)
  have hst : stateAfter (passStepP T LB eC eE K cellP).run (c, []) consumed =
      (c, consumed.foldl (passModel T LB eC eE K cellP c) []) := passStepProgram_foldl T LB eC eE K cellP c consumed []
  rw [hst]
  have en : n = 2 * (2 * eC.size c + 1 + (listBitEncoding (tabBits T LB K)).size []) + 1 +
      (listBitEncoding eE).size es := by
    simp only [n, prodBitEncoding_size]
  have hc : eC.size c ≤ n := by omega
  have hes : ∀ e ∈ es, eE.size e ≤ n := fun e he =>
    (elementSize_le_listBitEncodingSize eE he).trans (by omega)
  have hlen : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize eE es
    omega
  have hW' := passModel_W T LB eC eE K cellP hW c hc consumed
    (fun e he => hes e (by rw [hsplit]; exact List.mem_append_left _ he)) [] 0 (by intro t ht; simp at ht)
  have hl := length_passModel_foldl T LB eC eE K cellP c consumed []
  simp only [List.length_nil, Nat.zero_add] at hW' hl
  generalize consumed.foldl (passModel T LB eC eE K cellP c) [] = tabs at hW' hl
  have htabs := listBitEncoding_size_le (tabBits T LB K) tabs _ fun t ht => tab_size_le T LB K t (hW' t ht)
  have esz : (prodBitEncoding eC (listBitEncoding (tabBits T LB K))).size (c, tabs) =
      2 * eC.size c + 1 + (listBitEncoding (tabBits T LB K)).size tabs := prodBitEncoding_size _ _ _
  rw [esz]
  exact passCap_arith (m := tabs.length) (by omega) (by omega) hc htabs

end Pass

end SymPlGH.Evaluation.Odd.Record.EvenProg
