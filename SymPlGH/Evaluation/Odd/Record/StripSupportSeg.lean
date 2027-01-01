module

public import SymPlGH.Evaluation.Odd.Record.LabelSegments
public import SymPlGH.Evaluation.Odd.Record.Row.RowOkSegmentP
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The supports of the bent strips at the transports and the segment of their directions

Lemma 14.36 at a word subdivision, with the quotient lemma of Section 12.

At total lines the support of the bent strip of a transport at a column is the domain when the column is reached at
the lift of the transport and empty otherwise. So the supports are definitions of the fold free of the tuple: at every
token and key of a column and a slot, in the order of the keys of the segment of the fibres (`okSegKeys`), the union
of one piece naming nothing when the key passes a test and of no piece otherwise (`stripSupDefs`). The relation of the
definition at the key `i` of the token at `m` is the domain where the key passes the test (`foldRel_stripSup`), and the
definitions have the facts of the fold on a preserved domain (`preFacts_stripSupDefs`).

The labels of the directions of the bent strips form a segment of the labels of the fold (`dirSeg`): `nb` labels per
token, the label `t nb + c` reading at a transport token `t` the direction at the column `c` through a program of the
query, a constant at the other tokens (`dirSeg_lab`). It has no readings: the fibres of the directions are taken on the
supports, where the directions are congruences, by the segment of the fibres; so it is congruent on every domain
(`dirSeg_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs FoldRel foldRel_eq foldDefRel_none DefRel
  FramePieceRel)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (isNatProgram isNatProgram_run)

/-! ## The supports -/

section Supports

variable {n q r : ℕ} {ι : Type}

/-- **The supports of the bent strips at total lines** (Lemma 14.36): at every token and key of the segment, in
order, the union of one piece naming nothing (the domain) when the key passes the test `sup` at the token, of no piece
(the empty relation) otherwise. -/
def stripSupDefs (toks : List ℕ) (keys : List ι) (sup : ℕ → ι → Bool) : FoldDefs r :=
  (okSegKeys toks keys).map fun p => (if sup p.1 p.2 then [(([] : List ℕ), ([] : List ℕ))] else [], none)

/-- The strip support definitions have one entry per token and key. -/
theorem length_stripSupDefs (toks : List ℕ) (keys : List ι) (sup : ℕ → ι → Bool) :
    (stripSupDefs (r := r) toks keys sup).length = toks.length * keys.length := by
  rw [stripSupDefs, List.length_map, length_okSegKeys]

variable (dom : (Fin n → Fin q) → Prop) (base : ℕ → (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (toks : List ℕ) (keys : List ι) (sup : ℕ → ι → Bool)

/-- **The relation of a support definition** is the domain when its key passes the test, empty otherwise. -/
theorem foldRel_stripSupDefs (pre₀ rest : FoldDefs r) {j : ℕ} (hj : j < (okSegKeys toks keys).length) :
    FoldRel dom base lab (pre₀ ++ (stripSupDefs toks keys sup ++ rest)) (pre₀.length + j) =
      fun z => dom z ∧ sup (okSegKeys toks keys)[j].1 (okSegKeys toks keys)[j].2 = true := by
  have hj' : j < (stripSupDefs (r := r) toks keys sup).length := by
    rw [stripSupDefs, List.length_map]
    exact hj
  have hk : pre₀.length + j < (pre₀ ++ (stripSupDefs toks keys sup ++ rest)).length := by
    simp only [List.length_append]
    omega
  rw [foldRel_eq dom base lab _ hk]
  have hget : (pre₀ ++ (stripSupDefs toks keys sup ++ rest))[pre₀.length + j] =
      (if sup (okSegKeys toks keys)[j].1 (okSegKeys toks keys)[j].2 then [(([] : List ℕ), ([] : List ℕ))] else [],
        none) := by
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hj']
    simp [stripSupDefs]
  rw [hget, foldDefRel_none]
  funext z
  unfold DefRel FramePieceRel
  by_cases hs : sup (okSegKeys toks keys)[j].1 (okSegKeys toks keys)[j].2 = true <;> simp [hs]

/-- **The relation of the support at the key `i` of the token at `m`**: the domain where the key passes the test at the
token. -/
theorem foldRel_stripSup (pre₀ rest : FoldDefs r) {m i : ℕ} (hm : m < toks.length) (hi : i < keys.length) :
    FoldRel dom base lab (pre₀ ++ (stripSupDefs toks keys sup ++ rest)) (pre₀.length + (m * keys.length + i)) =
      fun z => dom z ∧ sup toks[m] keys[i] = true := by
  have hlt : m * keys.length + i < (okSegKeys toks keys).length := by
    rw [length_okSegKeys]
    exact okSeg_bound toks keys hm hi
  rw [foldRel_stripSupDefs dom base lab toks keys sup pre₀ rest hlt, getElem_okSegKeys toks keys hm hi hlt]

/-- **The supports have the facts of the fold** (Section 12) on a preserved domain: their pieces name nothing, they
have no fibres, and their relations, the domain or the empty relation, are preserved. -/
theorem preFacts_stripSupDefs (op : Fin q → Fin q → Fin q → Fin q) (hdom : PreservesRelation op dom)
    (pre₀ rest : FoldDefs r) :
    PreFacts op dom lab (pre₀ ++ (stripSupDefs toks keys sup ++ rest)) pre₀.length
      (stripSupDefs toks keys sup) := by
  have hlen : ∀ j, j < (stripSupDefs (r := r) toks keys sup).length → j < (okSegKeys toks keys).length := by
    intro j hj
    rwa [stripSupDefs, List.length_map] at hj
  have hget : ∀ j (h : j < (stripSupDefs (r := r) toks keys sup).length), (stripSupDefs (r := r) toks keys sup)[j] =
      (if sup ((okSegKeys toks keys)[j]'(hlen j h)).1 ((okSegKeys toks keys)[j]'(hlen j h)).2 then
        [(([] : List ℕ), ([] : List ℕ))] else [], none) := by
    intro j h
    simp [stripSupDefs]
  refine ⟨fun j h pc hpc => ?_, fun j h ref href => ?_, fun j h _ => ?_, fun j h ref href => ?_⟩
  · rw [hget j h] at hpc
    split_ifs at hpc
    · rw [List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun i hi => absurd hi List.not_mem_nil⟩
    · exact absurd hpc List.not_mem_nil
  · rw [hget j h] at href
    exact absurd href (by simp)
  · rw [foldRel_stripSupDefs dom (fun _ _ => False) lab toks keys sup pre₀ rest (hlen j h)]
    intro z₁ z₂ z₃ h₁ h₂ h₃
    exact ⟨hdom z₁ z₂ z₃ h₁.1 h₂.1 h₃.1, h₁.2⟩
  · rw [hget j h] at href
    exact absurd href (by simp)

end Supports

/-! ## A case analysis on a number -/

section Cases

variable {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O}

/-- **The case analysis of a number below a bound**: the program `ps k` at the value `k` of `k` below `n`, the program
`d` otherwise. -/
def natCaseProgram (k : Program I ℕ eI NB) (ps : ℕ → Program I O eI eO) (d : Program I O eI eO) : ℕ → Program I O eI eO
  | 0 => d
  | n + 1 => ifProgram (isNatProgram k n) (ps n) (natCaseProgram k ps d n)

/-- Running `natCaseProgram` selects the program indexed by `k` below `n`, else the default. -/
theorem natCaseProgram_run (k : Program I ℕ eI NB) (ps : ℕ → Program I O eI eO) (d : Program I O eI eO) :
    ∀ (n : ℕ) (i : I), (natCaseProgram k ps d n).run i = if k.run i < n then (ps (k.run i)).run i else d.run i
  | 0, i => by simp [natCaseProgram]
  | n + 1, i => by
      simp only [natCaseProgram, ifProgram_run, isNatProgram_run]
      rw [natCaseProgram_run k ps d n i]
      by_cases h : k.run i = n
      · simp [h]
      · have e : k.run i < n + 1 ↔ k.run i < n := by omega
        simp [h, e]

end Cases

/-! ## The segment of the labels of the directions -/

section Directions

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}

/-- The token of a label of the segment of the directions with `nb` labels per token, at a query. -/
abbrev dirTokQ (nb : ℕ) : Program ((Context × ℕ) × List (Fin q)) ℕ (labelQueryBits bits q) NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (((projectSecond bits NB).comp (projectFirst _ _)).fanout
    (constant _ NB nb)))

/-- The column of a label of the segment of the directions with `nb` labels per token, at a query. -/
abbrev dirColQ (nb : ℕ) : Program ((Context × ℕ) × List (Fin q)) ℕ (labelQueryBits bits q) NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (((projectSecond bits NB).comp (projectFirst _ _)).fanout
    (constant _ NB nb)))

/-- The query at the token of a label of the segment of the directions. -/
abbrev dirTokQuery (nb : ℕ) :
    Program ((Context × ℕ) × List (Fin q)) ((Context × ℕ) × List (Fin q)) (labelQueryBits bits q)
      (labelQueryBits bits q) :=
  (((projectFirst bits NB).comp (projectFirst _ _)).fanout (dirTokQ nb)).fanout (projectSecond _ _)

/-- **The segment of the labels of the directions of the bent strips** (Lemma 14.36): `nb` labels per token of the
count `tokP`; the label `t nb + c` is, at a token `t` passing `isTrP`, the direction at the column `c` read by `dirP c`
at the query of the token, and the constant `c₀` at the other tokens. It has no readings. -/
def dirSeg (nb : ℕ) (tokP : Program Context ℕ bits NB)
    (isTrP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
    (dirP : Fin nb → Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
    (c₀ : Fin r) : LabelSegment bits q r arity where
  lenP := multiplication.comp (tokP.fanout (constant bits NB nb))
  rdsProgram := constant bits _ []
  lab x ℓ a := if isTrP.run (x, ℓ / nb) = true then
      (if h : ℓ % nb < nb then (dirP ⟨ℓ % nb, h⟩).run ((x, ℓ / nb), List.ofFn a) else c₀) else c₀
  queryP := ifProgram (isTrP.comp (((projectFirst bits NB).comp (projectFirst _ _)).fanout (dirTokQ nb)))
    (natCaseProgram (dirColQ nb) (fun c => if h : c < nb then (dirP ⟨c, h⟩).comp (dirTokQuery nb) else constant _ _ c₀)
      (constant _ _ c₀) nb) (constant _ _ c₀)
  read x ℓ a := by
    simp only [ifProgram_run, natCaseProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, naturalDivMod_run]
    by_cases ht : isTrP.run (x, ℓ / nb) = true
    · by_cases hc : ℓ % nb < nb
      · simp [ht, hc]
      · simp [ht, hc]
    · simp [ht]
  rds_lt x lv hlv := by simp at hlv

variable (nb : ℕ) (tokP : Program Context ℕ bits NB) (isTrP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (dirP : Fin nb → Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q) (finBitEncoding r))
  (c₀ : Fin r)

/-- The segment of the directions has `nb` labels per token. -/
theorem dirSeg_lenP (x : Context) :
    (dirSeg (arity := arity) nb tokP isTrP dirP c₀).lenP.run x = tokP.run x * nb := by
  simp [dirSeg]

/-- **The label of the direction at the column `c` of a transport token `t`** is the direction read by `dirP c` at the
query of the token. -/
theorem dirSeg_lab (x : Context) (t : ℕ) (c : Fin nb) (ht : isTrP.run (x, t) = true) (a : Fin (arity x) → Fin q) :
    (dirSeg (arity := arity) nb tokP isTrP dirP c₀).lab x (t * nb + c) a = (dirP c).run ((x, t), List.ofFn a) := by
  have hnb : 0 < nb := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hdiv : (t * nb + c) / nb = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnb, Nat.div_eq_of_lt c.2, Nat.zero_add]
  have hmod : (t * nb + c) % nb = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
  have hc : (t * nb + c) % nb < nb := by rw [hmod]; exact c.2
  have hfin : (⟨(t * nb + c) % nb, hc⟩ : Fin nb) = c := Fin.ext hmod
  simp only [dirSeg, hdiv, ht, ite_true, dite_eq_left hc, hfin]

/-- **The segment of the directions is congruent on every domain**: it has no readings. -/
theorem dirSeg_congruent (op : Fin q → Fin q → Fin q → Fin q) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) :
    (dirSeg (arity := arity) nb tokP isTrP dirP c₀).Congruent op D := by
  intro x lv hlv
  simp [dirSeg] at hlv

end Directions


/-! ## The supports as a program -/

section Programs

open SymPlGH.Record.Direct.SeedKit (flatMapWith flatMapWith_run mapWith mapWith_run)
open SymPlGH.Evaluation.Summation (foldDefsBits foldDefBits)

variable {r : ℕ} {I : Type} {eI : BitEncoding I}

/-- **The definition of the support of a key as a program** of its test. -/
def supDefProgram {J : Type} {eJ : BitEncoding J} (supP : Program J Bool eJ BB) : Program J (FoldDef r) eJ (foldDefBits r) :=
  ifProgram supP (constant _ _ ([(([] : List ℕ), ([] : List ℕ))], none)) (constant _ _ ([], none))

/-- **The supports of the bent strips as a program**: at every token of `toksP` and every key of `keys`, the definition
of the support of the key at the token under the test `supP`. -/
def stripSupProgram (toksP : Program I (List ℕ) eI (listBitEncoding NB)) (keys : List (ℕ × ℕ))
    (supP : Program (I × (ℕ × (ℕ × ℕ))) Bool (keyInBits eI) BB) : Program I (FoldDefs r) eI (foldDefsBits r) :=
  let tokP : Program (ℕ × I) (FoldDefs r) (prodBitEncoding NB eI) (foldDefsBits r) :=
    (mapWith ((supDefProgram supP).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout
      (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _))))).comp
      ((constant _ (listBitEncoding (prodBitEncoding NB NB)) keys).fanout (Program.identity _))
  (flatMapWith tokP).comp (toksP.fanout (Program.identity _))

/-- **The program of the supports runs the supports** at the tokens of `toksP` under the test `supP`. -/
theorem stripSupProgram_run (toksP : Program I (List ℕ) eI (listBitEncoding NB)) (keys : List (ℕ × ℕ))
    (supP : Program (I × (ℕ × (ℕ × ℕ))) Bool (keyInBits eI) BB) (i : I) :
    (stripSupProgram (r := r) toksP keys supP).run i =
      stripSupDefs (toksP.run i) keys (fun t k => supP.run (i, (t, k))) := by
  simp only [stripSupProgram, supDefProgram, Program.comp_run, Program.fanout_run, flatMapWith_run, mapWith_run, constant_run,
    Program.identity_run, projectFirst_run, projectSecond_run, ifProgram_run, stripSupDefs, okSegKeys, List.map_flatMap,
    List.map_map]
  refine List.flatMap_congr fun t _ => List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  by_cases h : supP.run (i, (t, k)) = true <;> simp [h]

end Programs

/-! ## The keys of the columns and the slots -/

section Keys

/-- **The keys of the columns below `nb` and the slots below `dS`**, the column first. -/
def stripKeys (nb dS : ℕ) : List (ℕ × ℕ) := (List.range nb).flatMap fun c => (List.range dS).map fun a => (c, a)

/-- The strip keys have `nb * dS` entries. -/
theorem length_stripKeys (nb dS : ℕ) : (stripKeys nb dS).length = nb * dS := by
  induction nb with
  | zero => simp [stripKeys]
  | succ nb ih =>
      simp only [stripKeys, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        List.length_map, List.length_range] at ih ⊢
      rw [ih, Nat.succ_mul]

/-- The key at `c dS + a` is the column `c` and the slot `a`. -/
theorem getElem_stripKeys (nb dS : ℕ) {c a : ℕ} (hc : c < nb) (ha : a < dS)
    (h : c * dS + a < (stripKeys nb dS).length) : (stripKeys nb dS)[c * dS + a] = (c, a) := by
  have e := getElem?_okSegKeys (List.range nb) (List.range dS) (m := c) (i := a) (by simpa using hc)
    (by simpa using ha)
  have hk : stripKeys nb dS = okSegKeys (List.range nb) (List.range dS) := rfl
  simp only [List.length_range, List.getElem_range] at e
  rw [← hk, List.getElem?_eq_getElem h] at e
  exact Option.some.inj e

end Keys

/-! ## The supports at the transport tokens -/

section Tokens

open EvenProg (addP addP_run)

variable {E A' : Type} {eE : BitEncoding E} {eA' : BitEncoding A'} {n q r : ℕ}
  (toksP : Program E (List A') eE (listBitEncoding eA')) (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (nb dS : ℕ)

/-- **The index of the support of a key at a token** after the base `b₁P`: the position of the token among the transport
tokens times the number of keys, plus the position `c dS + a` of the key. -/
def jBP (b₁P : Program E ℕ eE NB) : Program (E × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eE) NB :=
  addP (addP (b₁P.comp (projectFirst _ _))
      (multiplication.comp (((trIdxProgram toksP tagP).comp ((projectFirst _ _).fanout
        ((projectFirst _ _).comp (projectSecond _ _)))).fanout (constant _ NB (nb * dS)))))
    (addP (multiplication.comp (((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
      (constant _ NB dS))) ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- Running `jBP` computes the strip key index at a tagged token. -/
theorem jBP_run (b₁P : Program E ℕ eE NB) (e : E) (t c a : ℕ) :
    (jBP toksP tagP nb dS b₁P).run (e, (t, (c, a))) =
      b₁P.run e + ((trIdxProgram toksP tagP).run (e, t) * (nb * dS) + (c * dS + a)) := by
  simp only [jBP, addP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    multiplication_run]
  omega

variable (dom : (Fin n → Fin q) → Prop) (base : ℕ → (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (sup : ℕ → ℕ × ℕ → Bool)

/-- **The relation of the support of a key at a transport token**, at the index of `jBP`: the domain where the key
passes the test at the token. -/
theorem foldRel_stripSup_tok (b₁P : Program E ℕ eE NB) (e : E) (pre₀ rest : FoldDefs r)
    (hb : b₁P.run e = pre₀.length) {t c a : ℕ} (ht : t ∈ (trToksProgram toksP tagP).run e) (hc : c < nb) (ha : a < dS) :
    FoldRel dom base lab (pre₀ ++ (stripSupDefs ((trToksProgram toksP tagP).run e) (stripKeys nb dS) sup ++ rest))
        ((jBP toksP tagP nb dS b₁P).run (e, (t, (c, a)))) = fun z => dom z ∧ sup t (c, a) = true := by
  obtain ⟨hm, hget⟩ := trToks_getElem_trIdx toksP tagP e ht
  have hi : c * dS + a < (stripKeys nb dS).length := by
    rw [length_stripKeys]
    calc c * dS + a < c * dS + dS := Nat.add_lt_add_left ha _
      _ = (c + 1) * dS := (Nat.succ_mul c dS).symm
      _ ≤ nb * dS := Nat.mul_le_mul_right _ hc
  rw [jBP_run, hb, ← length_stripKeys nb dS]
  rw [foldRel_stripSup dom base lab _ _ sup pre₀ rest hm hi, hget, getElem_stripKeys nb dS hc ha hi]

/-- **The index of the support of a key at a transport token lies in the supports** placed at the base. -/
theorem jB_lt (b₁P : Program E ℕ eE NB) (e : E) {t c a : ℕ} (ht : t ∈ (trToksProgram toksP tagP).run e) (hc : c < nb)
    (ha : a < dS) :
    (jBP toksP tagP nb dS b₁P).run (e, (t, (c, a))) <
      b₁P.run e + (stripSupDefs (r := r) ((trToksProgram toksP tagP).run e) (stripKeys nb dS) sup).length := by
  obtain ⟨hm, -⟩ := trToks_getElem_trIdx toksP tagP e ht
  have hi : c * dS + a < (stripKeys nb dS).length := by
    rw [length_stripKeys]
    calc c * dS + a < c * dS + dS := Nat.add_lt_add_left ha _
      _ = (c + 1) * dS := (Nat.succ_mul c dS).symm
      _ ≤ nb * dS := Nat.mul_le_mul_right _ hc
  rw [jBP_run, length_stripSupDefs, ← length_stripKeys nb dS]
  have := okSeg_bound _ _ hm hi
  omega

end Tokens

end SymPlGH.Evaluation.Odd.Record
