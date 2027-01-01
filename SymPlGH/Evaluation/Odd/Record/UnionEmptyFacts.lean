module

public import SymPlGH.Evaluation.Odd.Record.UnionFibrePreFacts
public import SymPlGH.Evaluation.Odd.Record.UnionTabP
public import SymPlGH.Even.Direct.Compile.CompileProgramBasic

/-!
# The empty definition before the unions of the fibres of tables

Lemma 14.36 (the decoration clause), with the definitions by unions and by
fibres of Section 12.

A definition with no pieces and no fibre is empty (`foldRel_not_of_empty`). Placed before the unions of the fibres of
tables, it gives the keys that are not word subdivisions a table: their unions are empty
(`foldRel_unionBlocks_not_of_empty`), and the empty definition followed by the unions has the facts of the fold
(`preFacts_empty_unionBlocks`). The table of a union then reads the empty definition at the keys of offset `0`
(`unionTabZP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef FoldRel foldRel_eq foldDefRel_none DefRel unionBlocks
  length_unionBlocks foldRel_unionBlocks)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

/-! ## The table of a union with the empty definition at the keys of offset `0` -/

section Tables

variable {E : Type} {eE : BitEncoding E} {H : Type} [Fintype H] {nG : ℕ}

/-- **The table of a union of a key** at a table and a member: the empty definition `s` at the keys of offset `0`, the
table `U` otherwise. -/
def unionTabZP (sP : Program E ℕ eE NB)
    (U : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
        (prodBitEncoding NB (finBitEncoding nG))) NB) :
    Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
        (prodBitEncoding NB (finBitEncoding nG))) NB :=
  ifProgram (equal.comp (((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))).fanout
      (constant _ NB 0)))
    (sP.comp ((projectSecond _ _).comp (projectFirst _ _))) U

/-- Running the union table with the empty case reads the start at the empty key and the table
otherwise. -/
theorem unionTabZP_run (sP : Program E ℕ eE NB)
    (U : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
        (prodBitEncoding NB (finBitEncoding nG))) NB)
    (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (t : ℕ) (m : Fin nG) :
    (unionTabZP sP U).run ((a, e), (t, m)) = if a.1 = 0 then sP.run e else U.run ((a, e), (t, m)) := by
  simp only [unionTabZP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, equal_run, decide_eq_true_eq]

/-- At the empty key the union table reads the start. -/
theorem unionTabZP_run_zero (sP : Program E ℕ eE NB)
    (U : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
        (prodBitEncoding NB (finBitEncoding nG))) NB)
    (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (t : ℕ) (m : Fin nG) (ha : a.1 = 0) :
    (unionTabZP sP U).run ((a, e), (t, m)) = sP.run e := by
  simp only [unionTabZP_run, ha, ↓reduceIte]

/-- At a nonempty key the union table reads the table. -/
theorem unionTabZP_run_pos (sP : Program E ℕ eE NB)
    (U : Program (((ℕ × H × (ℕ × Bool) × ℕ) × E) × (ℕ × Fin nG)) ℕ
      (prodBitEncoding (prodBitEncoding (stripSiteBits (prodBitEncoding NB BB)) eE)
        (prodBitEncoding NB (finBitEncoding nG))) NB)
    (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) (t : ℕ) (m : Fin nG) (ha : a.1 ≠ 0) :
    (unionTabZP sP U).run ((a, e), (t, m)) = U.run ((a, e), (t, m)) := by
  simp only [unionTabZP_run, ha, ↓reduceIte]

end Tables

/-! ## The empty definition -/

/-- **A block that starts with a definition**: when the definitions of a list from `s` on, as many as `[a] ++ U`, are
`[a] ++ U`, the definition `s` is `a` and those from `s + 1` on, as many as `U`, are `U`. -/
theorem drop_take_cons_block {α : Type} (L : List α) (s : ℕ) (a : α) (U : List α)
    (h : (L.drop s).take ([a] ++ U).length = [a] ++ U) :
    L[s]? = some a ∧ (L.drop (s + 1)).take U.length = U := by
  have h1 := congrArg (List.drop 1) h
  have h0 := congrArg (fun l => l[0]?) h
  simp only [List.singleton_append, List.length_cons, List.drop_succ_cons, List.drop_zero, List.drop_take,
    List.drop_drop, Nat.add_sub_cancel] at h1 h0
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_take_of_lt (Nat.succ_pos _), List.getElem?_drop, Nat.add_zero] at h0
    simpa using h0
  · exact h1

section Empty

variable {r n d : ℕ} {op : Fin d → Fin d → Fin d → Fin d} {dom : (Fin n → Fin d) → Prop}
  {base : ℕ → (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}

/-- **A definition with no pieces and no fibre is empty.** -/
theorem foldRel_not_of_empty (defs : FoldDefs r) {k : ℕ} (hk : defs[k]? = some ([], none))
    (z : Fin n → Fin d) : ¬ FoldRel dom base lab defs k z := by
  have hlt : k < defs.length := by
    rcases Nat.lt_or_ge k defs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk
      exact absurd hk (by simp)
  have e : defs[k] = ([], none) := by
    rw [List.getElem?_eq_getElem hlt] at hk
    exact Option.some.inj hk
  rw [foldRel_eq dom base lab defs hlt, e, foldDefRel_none]
  rintro ⟨pc, hpc, -⟩
  exact absurd hpc List.not_mem_nil

/-- **A label is a congruence on an empty relation.** -/
theorem labelCongruence_of_not {Q : Type} (S : (Fin n → Fin d) → Prop) (hS : ∀ z, ¬ S z)
    (ℓ : (Fin n → Fin d) → Q) : LabelCongruence op S ℓ := by
  intro a _ _ _ _ _ ha
  exact absurd ha (hS a)

/-- **An empty relation is preserved.** -/
theorem preservesRelation_of_not (S : (Fin n → Fin d) → Prop) (hS : ∀ z, ¬ S z) : PreservesRelation op S := by
  intro a _ _ ha
  exact absurd ha (hS a)

variable (pre : FoldDefs r)

/-- **The empty definition has the facts of the fold** at its place `s₀`, when it is the definition `s₀` of the
fold. -/
theorem preFacts_empty {s₀ : ℕ} (h₀ : pre[s₀]? = some ([], none)) :
    PreFacts op dom lab pre s₀ [([], none)] := by
  refine ⟨fun j h pc hpc => ?_, fun j h ref href => ?_, fun j h _ => ?_, fun j h ref href => ?_⟩
  · have hj : j = 0 := by simpa using h
    subst hj
    exact absurd hpc List.not_mem_nil
  · have hj : j = 0 := by simpa using h
    subst hj
    exact absurd href (by simp)
  · have hj : j = 0 := by simpa using h
    subst hj
    exact preservesRelation_of_not _ (foldRel_not_of_empty (dom := dom) (base := fun _ _ => False) (lab := lab) pre
      (by simpa using h₀))
  · have hj : j = 0 := by simpa using h
    subst hj
    exact absurd href (by simp)

variable {κ : Type} (nG nt : ℕ) (tabAt : κ → ℕ → Fin nG → ℕ) (ℓAt : κ → ℕ) (code : Fin nG → Fin r) (dk : κ)

/-- **The empty definition followed by the unions of the fibres of tables has the facts of the fold** at the place
`s₀` of the empty definition, when every table of a key is at most `s₀`, the relation of every union is preserved and
every fibre is a fibre of a label congruence on its table. -/
theorem preFacts_empty_unionBlocks (keys : List κ) (s₀ : ℕ) (h₀ : pre[s₀]? = some ([], none))
    (htab : ∀ a ∈ keys, ∀ t < nt, ∀ m, tabAt a t m < s₀ + 1)
    (hclosed : ∀ i < keys.length, ∀ t < nt,
      PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (s₀ + 1 + (i * nt + t) * (nG + 1) + nG)))
    (hcong : ∀ i < keys.length, ∀ t < nt, ∀ m : Fin nG,
      LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre (tabAt (keys.getD i dk) t m))
        (lab (ℓAt (keys.getD i dk)))) :
    PreFacts op dom lab pre s₀ (([], none) :: unionBlocks nG nt tabAt ℓAt code dk keys (s₀ + 1)) := by
  have h := PreFacts.append (preFacts_empty (op := op) (dom := dom) (lab := lab) pre h₀)
    (preFacts_unionBlocks nG nt tabAt ℓAt code dk keys (s₀ + 1) htab hclosed hcong)
  simpa using h

/-- **A union at a key whose tables are empty is empty**, among the unions placed at `s₀`, every table of a key
earlier. -/
theorem foldRel_unionBlocks_not_of_empty (keys : List κ) (s₀ : ℕ)
    (hblk : (pre.drop s₀).take (keys.length * nt * (nG + 1)) = unionBlocks nG nt tabAt ℓAt code dk keys s₀)
    (hlen : s₀ + keys.length * nt * (nG + 1) ≤ pre.length) (htab : ∀ a ∈ keys, ∀ t < nt, ∀ m, tabAt a t m < s₀)
    {i t : ℕ} (hi : i < keys.length) (ht : t < nt)
    (hempty : ∀ m z, ¬ FoldRel dom base lab pre (tabAt keys[i] t m) z) (z : Fin n → Fin d) :
    ¬ FoldRel dom base lab pre (s₀ + (i * nt + t) * (nG + 1) + nG) z := by
  rw [foldRel_unionBlocks nG nt tabAt ℓAt code dk dom base lab pre keys s₀ hblk hlen htab hi ht z]
  rintro ⟨-, m, hm, -⟩
  exact hempty m z hm

end Empty

end SymPlGH.Evaluation.Odd.Record
