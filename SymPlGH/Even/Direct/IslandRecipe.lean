module

public import SymPlGH.Even.Direct.RecipeCalculus
public import SymPlGH.Even.Direct.RetireIsland

/-!
# The recipe of an island owner

Lemma 14.22 (the map `J_M(T) = d_Q^(-1/2) Σ_(x, z) T(x, z) h_(zx) ψ`, `T ∈ N`, contains `ψ` once, and the island is
replaced by the owner `J_M` fed by the vacuum `ω_N`), with Lemma 14.37 (
`u := (ev_A ⊗ I)(I_(A^v) ⊗ r_(L_f,A))(I_(A^v) ⊗ t ⊗ I_A)`, the
completed island coefficient `d_Q^(-1/2) u Λ_N`).

The recipe `islandJ` of an island owner whose ports read the word `W` takes the dual letter `N^v` of the current of
its vacuum and reads it by the unnormalised chart (the state `d_Q^(-1/2) j_M` on `[N, A^v, A]`, capped with the
input); it inserts the island state `Ψ`, a state on `W`, between the two strand ports, passes the strand through `W` by
one strip and closes the strand. The strip reads `Ψ` at its port `Y out` (the input of the passage), writes the output
at its port `Y in`, and the strand enters it at its leg out. Every step caps two adjacent parts of a word or inserts a
state between two parts of a word (`Expr.eval_comp_cap`, `Expr.eval_comp_insert`), so the recipe is plane, and

    `J(e_t)(r) = Σ_(x, z) Λ_t(z, x) Σ_u h^W_(x z)(r, u) Ψ(u)`,

the candidate of Lemma 14.22 on `W` with the unnormalised chart (`islandJ_eval`). The owner `J ∘ (ω ⊗ 1)` (shore R)
or `J ∘ (1 ⊗ ω)` (shore L) therefore has the value `Ψ` when the individual range of `Ψ` lies in the current of `ω`
(`islandOwnerJ_eval`).

* `IslandAddrs`, `IslandAddrs.Fits`: the words of the recipe.
* `islandJ`, `islandJ_eval`, `islandOwnerJ_eval`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The word addresses read by the recipe of an island owner. -/
structure IslandAddrs where
  /-- The input `[N^v]`. -/
  input : ℕ
  /-- The letter `[N]`. -/
  letter : ℕ
  /-- The chart word `[N, A^v, A]`. -/
  chart : ℕ
  /-- The empty word. -/
  empty : ℕ
  /-- The strand `[A]`. -/
  strand : ℕ
  /-- The dual strand `[A^v]`. -/
  dualStrand : ℕ
  /-- The pair `[A^v, A]`. -/
  pair : ℕ
  /-- The port word `W`. -/
  port : ℕ
  /-- The word of the strip, `[A] W [A^v] W^v`. -/
  strip : ℕ
  /-- The word `W [A]`. -/
  portStrand : ℕ
  /-- The word `[A^v, A] W`. -/
  pairPort : ℕ
  /-- The word `[A^v, A] W [A^v]`. -/
  pairPortDual : ℕ

/-- **The words at the addresses of an island recipe**: `N` the letter of the current of the vacuum, `A` the strand
letter, `W` the port word of the owner. The legs of the strip are read as `A` and `A^v`; the entry of a strip reads
only its two `Y` parts (`stripEntry`). -/
structure IslandAddrs.Fits (ad : IslandAddrs) (ws : WordProgram) (N A : ℕ) (W : Word) : Prop where
  input : ws.word ad.input = [(N,true)]
  letter : ws.word ad.letter = [(N,false)]
  chart : ws.word ad.chart = [(N,false),(A,true),(A,false)]
  empty : ws.word ad.empty = []
  strand : ws.word ad.strand = [(A,false)]
  dualStrand : ws.word ad.dualStrand = [(A,true)]
  pair : ws.word ad.pair = [(A,true),(A,false)]
  port : ws.word ad.port = W
  strip : ws.word ad.strip = [(A,false)] ++ (W ++ ([(A,true)] ++ WordNode.dualWord W))
  portStrand : ws.word ad.portStrand = W ++ [(A,false)]
  pairPort : ws.word ad.pairPort = [(A,true),(A,false)] ++ W
  pairPortDual : ws.word ad.pairPortDual = [(A,true),(A,false)] ++ (W ++ [(A,true)])

namespace IslandAddrs

variable (ad : IslandAddrs) (chartL stripL : ℕ) (Ψ : Expr)

/-- The input beside the chart: `[N^v] → [N^v, N, A^v, A]`. -/
def stage0 : Expr := .tensor (.identity ad.input) (.coupon chartL ad.empty ad.chart)

/-- The input capped with the chart, the unnormalised `Λ_N`: `[N^v] → [A^v, A]`. -/
def stage1 : Expr :=
  .comp (ad.stage0 chartL) (.tensor (.identity ad.empty) (.tensor (.cap ad.letter) (.identity ad.pair)))

/-- The island state inserted between the two strand ports: `[A^v] W [A]`. -/
def stage2 : Expr :=
  .comp (ad.stage1 chartL) (.tensor (.identity ad.dualStrand) (.tensor Ψ (.identity ad.strand)))

/-- The strip inserted after the dual strand: `[A^v] ([A] W [A^v] W^v) W [A]`. -/
def stage3 : Expr :=
  .comp (ad.stage2 chartL Ψ)
    (.tensor (.identity ad.dualStrand) (.tensor (.coupon stripL ad.empty ad.strip) (.identity ad.portStrand)))

/-- The port `Y out` of the strip capped with the island state: `[A^v, A] W [A^v, A]`. -/
def stage4 : Expr :=
  .comp (ad.stage3 chartL stripL Ψ) (.tensor (.identity ad.pairPortDual) (.tensor (.cap ad.port) (.identity ad.strand)))

/-- The leg out of the strip capped with the strand port of the chart: `[A^v, A] W`. -/
def stage5 : Expr :=
  .comp (ad.stage4 chartL stripL Ψ) (.tensor (.identity ad.pairPort) (.tensor (.cap ad.strand) (.identity ad.empty)))

end IslandAddrs

/-- **The recipe of an island owner** (Lemmas 14.22 and 14.37): the dual strand port of the chart capped with the
leg in of the strip, leaving the port word `W`. -/
def islandJ (chartL stripL : ℕ) (Ψ : Expr) (ad : IslandAddrs) : Expr :=
  .comp (ad.stage5 chartL stripL Ψ) (.tensor (.identity ad.empty) (.tensor (.cap ad.strand) (.identity ad.port)))

/-- The entry of a strip coupon on a word `[a] Y [a'] Y^v`: its legs are read only through their colours. -/
theorem stripEntry_eq' {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) (a a' : Letter) (Y : Word) (i j : ℕ)
    (y y' : List ℕ) (ly : y.length = Y.length) (ly' : y'.length = Y.length) :
    ReplayTable.stripEntry n h ([a] ++ (Y ++ ([a'] ++ WordNode.dualWord Y))) ([i] ++ (y ++ ([j] ++ y'.reverse))) =
      wordBlock n h Y j i y y' := by
  have dl : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  have m : (([a] ++ (Y ++ ([a'] ++ WordNode.dualWord Y))).length - 2) / 2 = Y.length := by
    simp only [List.length_append,List.length_singleton,dl]
    omega
  have readY : (([a] ++ (Y ++ ([a'] ++ WordNode.dualWord Y))).drop 1).take Y.length = Y := by simp
  have rest1 : (y ++ j :: y'.reverse).drop Y.length = j :: y'.reverse := by
    rw [← ly,List.drop_left]
  have rest2 : (y ++ j :: y'.reverse).drop (Y.length + 1) = y'.reverse := by
    rw [← ly]
    simp
  have rest3 : (y ++ j :: y'.reverse).take Y.length = y := by
    rw [← ly,List.take_left]
  unfold ReplayTable.stripEntry
  dsimp only
  rw [m,readY]
  simp only [List.cons_append,List.nil_append]
  rw [rest1,rest2,rest3,List.reverse_reverse]
  rfl

/-- The dual of a one-letter word flips the letter. -/
theorem dualWord_singleton_letter (n : ℕ) (b : Bool) : WordNode.dualWord [(n,b)] = [(n,!b)] := by
  simp [WordNode.dualWord]

/-- An index below the dimension is a valid assignment of a one-letter word. -/
theorem valid_singleton_lt {dim : ℕ → ℕ} {a : Letter} {i : ℕ} (hi : i < dim a.1) : Valid dim [a] [i] :=
  List.Forall₂.cons hi List.Forall₂.nil

/-- The valid assignments of a one-letter word are the indices below its dimension. -/
theorem singleton_valid_iff {dim : ℕ → ℕ} {a : Letter} {l : List ℕ} : Valid dim [a] l ↔ ∃ i, i < dim a.1 ∧ l = [i] := by
  constructor
  · intro v
    cases v with
    | cons h t =>
        cases t
        exact ⟨_,h,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact valid_singleton_lt hi

section Stages

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) {ad : IslandAddrs} {N S : ℕ} {W : Word}
  (chartL stripL : ℕ) (Ψ : Expr)

/-- The value of the first stage of the island recipe at `[z, x]` and `[t]` is the chart coupon
    entry at `[t, z, x]`. -/
theorem IslandAddrs.stage1_eval (fits : ad.Fits ws N S W) (z x t : ℕ) (hz : z < A.dim S) (hx : x < A.dim S)
    (ht : t < A.dim N) :
    (ad.stage1 chartL).eval A ws [z,x] [t] = A.coupon chartL [] [(N,false),(S,true),(S,false)] [t,z,x] [] := by
  have typed : (ad.stage0 chartL).tgt ws =
      ws.word ad.empty ++ ((WordNode.dualWord (ws.word ad.letter) ++ ws.word ad.letter) ++ ws.word ad.pair) := by
    simp [IslandAddrs.stage0,Expr.tgt,fits.input,fits.chart,fits.empty,fits.letter,fits.pair,WordNode.dualWord]
  have vo : Valid A.dim (ws.word ad.empty ++ ws.word ad.pair) [z,x] := by
    rw [fits.empty,fits.pair]
    exact List.Forall₂.cons hz (List.Forall₂.cons hx List.Forall₂.nil)
  unfold IslandAddrs.stage1
  rw [Expr.eval_comp_cap A ws _ ad.empty ad.letter ad.pair typed [z,x] [t] vo,fits.letter,fits.empty]
  simp only [List.length_nil,List.take_zero,List.drop_zero,List.nil_append,dualWord_singleton_letter,Bool.not_false,sumOver]
  rw [Finset.sum_eq_single ⟨t,ht⟩]
  · simp [IslandAddrs.stage0,Expr.eval,Expr.tgt,Expr.src,fits.input,fits.empty,fits.chart]
  · intro n _ hn
    have : n.val ≠ t := fun h => hn (Fin.ext h)
    simp [IslandAddrs.stage0,Expr.eval,Expr.tgt,Expr.src,fits.input,fits.empty,fits.chart,this]
  · simp

/-- The value of the second stage of the island recipe at `z`, `u`, `x` and `t` is the value of `Ψ`
    at `u` times the value of the first stage at `[z, x]` and `[t]`. -/
theorem IslandAddrs.stage2_eval (fits : ad.Fits ws N S W) (hsrc : Ψ.src ws = []) (htgt : Ψ.tgt ws = W)
    (z x t : ℕ) (u : List ℕ) (hz : z < A.dim S) (hx : x < A.dim S) (vu : Valid A.dim W u) :
    (ad.stage2 chartL Ψ).eval A ws ([z] ++ (u ++ [x])) [t] = Ψ.eval A ws u [] * (ad.stage1 chartL).eval A ws [z,x] [t] := by
  have typed : (ad.stage1 chartL).tgt ws = ws.word ad.dualStrand ++ ws.word ad.strand := by
    simp [IslandAddrs.stage1,Expr.tgt,fits.empty,fits.pair,fits.dualStrand,fits.strand]
  have lu : u.length = W.length := (List.Forall₂.length_eq vu).symm
  have vo : Valid A.dim (ws.word ad.dualStrand ++ (Ψ.tgt ws ++ ws.word ad.strand)) ([z] ++ (u ++ [x])) := by
    rw [fits.dualStrand,htgt,fits.strand]
    exact List.rel_append (valid_singleton_lt hz) (List.rel_append vu (valid_singleton_lt hx))
  unfold IslandAddrs.stage2
  rw [Expr.eval_comp_insert A ws _ Ψ ad.dualStrand ad.strand hsrc typed _ [t] vo,fits.dualStrand,htgt]
  simp only [List.length_singleton,List.singleton_append,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero]
  rw [← lu,List.take_left,List.drop_left]

/-- The value of the third stage of the island recipe at `z`, `v`, `u`, `x` and `t` is the strip
    coupon entry at `v` times the value of the second stage. -/
theorem IslandAddrs.stage3_eval (fits : ad.Fits ws N S W) (hsrc : Ψ.src ws = []) (htgt : Ψ.tgt ws = W)
    (z x t : ℕ) (v u : List ℕ) (hz : z < A.dim S) (hx : x < A.dim S) (vu : Valid A.dim W u)
    (vv : Valid A.dim ([(S,false)] ++ (W ++ ([(S,true)] ++ WordNode.dualWord W))) v) :
    (ad.stage3 chartL stripL Ψ).eval A ws ([z] ++ (v ++ (u ++ [x]))) [t] =
      A.coupon stripL [] ([(S,false)] ++ (W ++ ([(S,true)] ++ WordNode.dualWord W))) v [] *
        (Ψ.eval A ws u [] * (ad.stage1 chartL).eval A ws [z,x] [t]) := by
  have typed : (ad.stage2 chartL Ψ).tgt ws = ws.word ad.dualStrand ++ ws.word ad.portStrand := by
    simp [IslandAddrs.stage2,Expr.tgt,htgt,fits.dualStrand,fits.strand,fits.portStrand]
  have hP : (Expr.coupon stripL ad.empty ad.strip).src ws = [] := by simp [Expr.src,fits.empty]
  have lv : v.length = ([(S,false)] ++ (W ++ ([(S,true)] ++ WordNode.dualWord W))).length :=
    (List.Forall₂.length_eq vv).symm
  have vo : Valid A.dim (ws.word ad.dualStrand ++ ((Expr.coupon stripL ad.empty ad.strip).tgt ws ++
      ws.word ad.portStrand)) ([z] ++ (v ++ (u ++ [x]))) := by
    simp only [Expr.tgt,fits.dualStrand,fits.strip,fits.portStrand]
    exact List.rel_append (valid_singleton_lt hz) (List.rel_append vv (List.rel_append vu (valid_singleton_lt hx)))
  unfold IslandAddrs.stage3
  rw [Expr.eval_comp_insert A ws _ _ ad.dualStrand ad.portStrand hP typed _ [t] vo]
  have hl : ((S,false) :: (W ++ (S,true) :: WordNode.dualWord W)).length = v.length := by
    rw [lv]
    simp
  have e1 : (([z] ++ (v ++ (u ++ [x]))).drop (ws.word ad.dualStrand).length).take
      ((Expr.coupon stripL ad.empty ad.strip).tgt ws).length = v := by
    simp only [fits.dualStrand,Expr.tgt,fits.strip,List.length_singleton,List.singleton_append,List.drop_succ_cons,
      List.drop_zero]
    rw [hl,List.take_left]
  have e2 : ([z] ++ (v ++ (u ++ [x]))).take (ws.word ad.dualStrand).length ++
      (([z] ++ (v ++ (u ++ [x]))).drop (ws.word ad.dualStrand).length).drop
        ((Expr.coupon stripL ad.empty ad.strip).tgt ws).length = [z] ++ (u ++ [x]) := by
    simp only [fits.dualStrand,Expr.tgt,fits.strip,List.length_singleton,List.singleton_append,List.drop_succ_cons,
      List.drop_zero,List.take_succ_cons,List.take_zero]
    rw [hl,List.drop_left]
  rw [e1,e2,IslandAddrs.stage2_eval A ws chartL Ψ fits hsrc htgt z x t u hz hx vu]
  simp [Expr.eval,fits.empty,fits.strip]

/-- The value of the fourth stage of the island recipe is the sum, over the assignments `d` of the
    dual word, of the third stage with `d` and its reverse inserted before the last index. -/
theorem IslandAddrs.stage4_eval (fits : ad.Fits ws N S W) (p : List ℕ) (y t : ℕ) (vp : Valid A.dim ([(S,true),(S,false)] ++ (W ++ [(S,true)])) p) (hy : y < A.dim S) :
    (ad.stage4 chartL stripL Ψ).eval A ws (p ++ [y]) [t] =
      sumOver A.dim (WordNode.dualWord W) (fun d =>
        (ad.stage3 chartL stripL Ψ).eval A ws (p ++ ((d ++ d.reverse) ++ [y])) [t]) := by
  have typed : (ad.stage3 chartL stripL Ψ).tgt ws =
      ws.word ad.pairPortDual ++ ((WordNode.dualWord (ws.word ad.port) ++ ws.word ad.port) ++ ws.word ad.strand) := by
    simp [IslandAddrs.stage3,Expr.tgt,fits.dualStrand,fits.strip,fits.portStrand,fits.pairPortDual,fits.port,
      fits.strand]
  have lp : p.length = ([(S,true),(S,false)] ++ (W ++ [(S,true)])).length := (List.Forall₂.length_eq vp).symm
  have vo : Valid A.dim (ws.word ad.pairPortDual ++ ws.word ad.strand) (p ++ [y]) := by
    rw [fits.pairPortDual,fits.strand]
    exact List.rel_append vp (valid_singleton_lt hy)
  unfold IslandAddrs.stage4
  rw [Expr.eval_comp_cap A ws _ ad.pairPortDual ad.port ad.strand typed (p ++ [y]) [t] vo,fits.pairPortDual,fits.port]
  rw [← lp,List.take_left,List.drop_left]

/-- The value of the fifth stage of the island recipe is the sum, over the assignments `d` of one
    letter, of the fourth stage with `d` and its reverse appended. -/
theorem IslandAddrs.stage5_eval (fits : ad.Fits ws N S W) (p : List ℕ) (t : ℕ)
    (vp : Valid A.dim ([(S,true),(S,false)] ++ W) p) :
    (ad.stage5 chartL stripL Ψ).eval A ws p [t] =
      sumOver A.dim [(S,true)] (fun d => (ad.stage4 chartL stripL Ψ).eval A ws (p ++ (d ++ d.reverse)) [t]) := by
  have typed : (ad.stage4 chartL stripL Ψ).tgt ws =
      ws.word ad.pairPort ++ ((WordNode.dualWord (ws.word ad.strand) ++ ws.word ad.strand) ++ ws.word ad.empty) := by
    simp [IslandAddrs.stage4,Expr.tgt,fits.pairPortDual,fits.strand,fits.pairPort,fits.empty,WordNode.dualWord]
  have lp : p.length = ([(S,true),(S,false)] ++ W).length := (List.Forall₂.length_eq vp).symm
  have vo : Valid A.dim (ws.word ad.pairPort ++ ws.word ad.empty) p := by
    rw [fits.pairPort,fits.empty,List.append_nil]
    exact vp
  unfold IslandAddrs.stage5
  rw [Expr.eval_comp_cap A ws _ ad.pairPort ad.strand ad.empty typed p [t] vo,fits.pairPort,fits.strand,
    dualWord_singleton_letter]
  simp only [Bool.not_false]
  rw [← lp,List.take_length,List.drop_length]
  simp only [List.append_nil]

/-- The value of the island recipe as a sum over its caps. -/
theorem islandJ_eval_caps (fits : ad.Fits ws N S W) (r : List ℕ) (t : ℕ) (vr : Valid A.dim W r) :
    (islandJ chartL stripL Ψ ad).eval A ws r [t] =
      sumOver A.dim [(S,true)] (fun d => (ad.stage5 chartL stripL Ψ).eval A ws ((d ++ d.reverse) ++ r) [t]) := by
  have typed : (ad.stage5 chartL stripL Ψ).tgt ws =
      ws.word ad.empty ++ ((WordNode.dualWord (ws.word ad.strand) ++ ws.word ad.strand) ++ ws.word ad.port) := by
    simp [IslandAddrs.stage5,Expr.tgt,fits.pairPort,fits.empty,fits.strand,fits.port,WordNode.dualWord]
  have vo : Valid A.dim (ws.word ad.empty ++ ws.word ad.port) r := by
    rw [fits.empty,fits.port,List.nil_append]
    exact vr
  unfold islandJ
  rw [Expr.eval_comp_cap A ws _ ad.empty ad.strand ad.port typed r [t] vo,fits.empty,fits.strand,dualWord_singleton_letter]
  simp only [Bool.not_false,List.length_nil,List.take_zero,List.drop_zero,List.nil_append]

/-- **The recipe of an island owner read on the port word** (Lemmas 14.22 and 14.37): at the port colours `r` and the
coordinate `t` of the current, `J` is the sum over the strand colours `z` (input of the passage, the dual strand port of
the chart) and `x` (its output, the strand port of the chart) of the chart entry times the passage of the strand
through `W` applied to `Ψ`, read on the strip with `Ψ` at its port `Y out`. -/
theorem islandJ_eval (fits : ad.Fits ws N S W) (hsrc : Ψ.src ws = []) (htgt : Ψ.tgt ws = W)
    (r : List ℕ) (t : ℕ) (vr : Valid A.dim W r) (ht : t < A.dim N) :
    (islandJ chartL stripL Ψ ad).eval A ws r [t] =
      ∑ z : Fin (A.dim S), ∑ x : Fin (A.dim S),
        A.coupon chartL [] [(N,false),(S,true),(S,false)] [t,z.val,x.val] [] *
          sumOver A.dim W (fun u =>
            A.coupon stripL [] ([(S,false)] ++ (W ++ ([(S,true)] ++ WordNode.dualWord W)))
              ([z.val] ++ (r ++ ([x.val] ++ u.reverse))) [] * Ψ.eval A ws u []) := by
  rw [islandJ_eval_caps A ws chartL stripL Ψ fits r t vr]
  simp only [sumOver]
  refine Finset.sum_congr rfl fun z _ => ?_
  have vp5 : Valid A.dim ([(S,true),(S,false)] ++ W) ([z.val] ++ [z.val] ++ r) := by
    simp only [List.cons_append]
    exact List.Forall₂.cons z.isLt (List.Forall₂.cons z.isLt vr)
  have e5 : ([z.val] ++ [z.val].reverse) ++ r = [z.val] ++ [z.val] ++ r := by simp
  rw [e5,IslandAddrs.stage5_eval A ws chartL stripL Ψ fits _ t vp5]
  simp only [sumOver]
  refine Finset.sum_congr rfl fun x _ => ?_
  have vp4 : Valid A.dim ([(S,true),(S,false)] ++ (W ++ [(S,true)])) ([z.val] ++ [z.val] ++ r ++ [x.val]) := by
    simp only [List.cons_append,List.append_assoc]
    exact List.Forall₂.cons z.isLt (List.Forall₂.cons z.isLt (List.rel_append vr (valid_singleton_lt x.isLt)))
  have e4 : [z.val] ++ [z.val] ++ r ++ ([x.val] ++ [x.val].reverse) = ([z.val] ++ [z.val] ++ r ++ [x.val]) ++ [x.val] := by
    simp
  rw [e4,IslandAddrs.stage4_eval A ws chartL stripL Ψ fits _ x.val t vp4 x.isLt]
  rw [sumOver_dualWord A.dim W]
  rw [← sumOver_mul_left]
  refine sumOver_congr A.dim W fun u vu => ?_
  have vv : Valid A.dim ([(S,false)] ++ (W ++ ([(S,true)] ++ WordNode.dualWord W)))
      ([z.val] ++ (r ++ ([x.val] ++ u.reverse))) := by
    exact List.rel_append (valid_singleton_lt z.isLt) (List.rel_append vr (List.rel_append (valid_singleton_lt x.isLt)
      (valid_dualWord_reverse vu)))
  have e3 : [z.val] ++ [z.val] ++ r ++ [x.val] ++ ((u.reverse ++ u.reverse.reverse) ++ [x.val]) =
      [z.val] ++ (([z.val] ++ (r ++ ([x.val] ++ u.reverse))) ++ (u ++ [x.val])) := by
    simp
  rw [e3,IslandAddrs.stage3_eval A ws chartL stripL Ψ fits hsrc htgt z.val x.val t _ u z.isLt x.isLt vu vv,
    IslandAddrs.stage1_eval A ws chartL fits z.val x.val t z.isLt x.isLt ht]
  ring

/-- The source of the island recipe is the dual source letter. -/
theorem islandJ_src (fits : ad.Fits ws N S W) : (islandJ chartL stripL Ψ ad).src ws = [(N,true)] := by
  simp [islandJ,IslandAddrs.stage5,IslandAddrs.stage4,IslandAddrs.stage3,IslandAddrs.stage2,IslandAddrs.stage1,
    IslandAddrs.stage0,Expr.src,fits.input,fits.empty]

/-- The target of the island recipe is the word `W`. -/
theorem islandJ_tgt (fits : ad.Fits ws N S W) : (islandJ chartL stripL Ψ ad).tgt ws = W := by
  simp [islandJ,Expr.tgt,fits.empty,fits.port]

end Stages

section Owner

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {s : Bool}

/-- The coupon of a chart in the replay alphabet is its old coupon. -/
theorem ReplayTable.alphabet_coupon_charts (T : ReplayTable K) {s : Bool} {l : ℕ} (hl : l ∈ T.charts s) :
    T.alphabet.coupon l = T.old.coupon l := by
  obtain ⟨-,copy,cP,cQ,strips,-⟩ := T.chartsApart s l hl
  rw [ReplayTable.alphabet_coupon_physical T (strips false).1 (strips true).1]
  funext U V o i
  simp [physicalAlphabet,copy,cP,cQ]

/-- The coupon of a vacuum in the replay alphabet is its old coupon. -/
theorem ReplayTable.alphabet_coupon_vacuum (T : ReplayTable K) {s : Bool} {l : ℕ} (hl : l ∈ T.vacua s) :
    T.alphabet.coupon l = T.old.coupon l := by
  have old := T.vacuaOld s l hl
  have notL : l ≠ T.strip false := fun h => (T.stripDistinct.2 false).2.2.2 (h ▸ old)
  have notR : l ≠ T.strip true := fun h => (T.stripDistinct.2 true).2.2.2 (h ▸ old)
  have copy : l ≠ T.L.copy := fun h => T.physicalLabels.1 (h ▸ old)
  have cP : l ≠ T.L.cornerP := fun h => T.physicalLabels.2.1 (h ▸ old)
  have cQ : l ≠ T.L.cornerQ := fun h => T.physicalLabels.2.2 (h ▸ old)
  rw [ReplayTable.alphabet_coupon_physical T notL notR]
  funext U V o i
  simp [physicalAlphabet,copy,cP,cQ]

/-- **The recipe of an island owner reads the candidate** (Lemma 14.22): with the unnormalised chart of the vacuum `ω`
and the strip of its shore, at a valid assignment `r` of the port word `W` (old letters) and a coordinate `t` of the
current, `J(e_t)(r)` is the candidate `d_Q^(-1/2) Σ_(x, z) chart_t(z, x) (h^W_(x z) ψ)(r)` of Lemma 14.22 on `W`. -/
theorem islandJ_candidate (I : T.IslandCompletion X s) (ω : ℕ) (hω : ω ∈ T.vacua s) (W : Word)
    (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (Ψ : Expr) (ψ : List ℕ → K) (ws : WordProgram) (ad : IslandAddrs)
    (fits : ad.Fits ws (X.vacLetter ω) (T.L.strand s) W) (hsrc : Ψ.src ws = []) (htgt : Ψ.tgt ws = W)
    (hΨ : ∀ u, Valid T.alphabet.dim W u → Ψ.eval T.alphabet ws u [] = ψ u)
    (r : List ℕ) (vr : Valid T.alphabet.dim W r) (t : ℕ) (ht : t < T.old.dim (X.vacLetter ω)) :
    (islandJ (I.chartRaw ω) (T.strip s) Ψ ad).eval T.alphabet ws r [t] =
      islandCandidate T X s I.chart (I.candidateScale ω : K) ω W ψ t r := by
  have dimN : T.alphabet.dim (X.vacLetter ω) = T.old.dim (X.vacLetter ω) := T.dim_old (X.letterOld s ω hω)
  have dimS : T.alphabet.dim (T.L.strand s) = T.q := T.dim_strand s
  rw [islandJ_eval T.alphabet ws (I.chartRaw ω) (T.strip s) Ψ fits hsrc htgt r t vr (by rw [dimN]; exact ht)]
  have inner : ∀ z x : ℕ,
      T.alphabet.coupon (I.chartRaw ω) [] [(X.vacLetter ω,false),(T.L.strand s,true),(T.L.strand s,false)] [t,z,x] [] *
        sumOver T.alphabet.dim W (fun u => T.alphabet.coupon (T.strip s) []
          ([(T.L.strand s,false)] ++ (W ++ ([(T.L.strand s,true)] ++ WordNode.dualWord W)))
          ([z] ++ (r ++ ([x] ++ u.reverse))) [] * Ψ.eval T.alphabet ws u []) =
      (I.candidateScale ω : K) * (T.old.coupon (I.chart ω) [] (chartWord T X s ω) [t,z,x] [] *
        sumOver T.old.dim W (fun y' => wordBlock T.q (T.pass s) W x z r y' * ψ y')) := by
    intro z x
    have strip : ∀ u, Valid T.alphabet.dim W u →
        T.alphabet.coupon (T.strip s) []
          ([(T.L.strand s,false)] ++ (W ++ ([(T.L.strand s,true)] ++ WordNode.dualWord W)))
          ([z] ++ (r ++ ([x] ++ u.reverse))) [] * Ψ.eval T.alphabet ws u [] =
        wordBlock T.q (T.pass s) W x z r u * ψ u := by
      intro u vu
      rw [T.alphabet_coupon_strip,stripEntry_eq' T.q (T.pass s) _ _ W z x r u
        (List.Forall₂.length_eq vr).symm (List.Forall₂.length_eq vu).symm,hΨ u vu]
    rw [sumOver_congr T.alphabet.dim W strip,T.sumOver_old_dim W old,T.alphabet_coupon_charts (I.chartRawMem ω hω)]
    have raw := I.chartRawScale ω hω t z x
    simp only [chartWord] at raw ⊢
    rw [raw]
    ring
  unfold islandCandidate
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finCongr dimS) _ _ fun z => ?_
  refine Fintype.sum_equiv (finCongr dimS) _ _ fun x => ?_
  simp only [finCongr_apply,Fin.val_cast]
  exact inner x.val z.val

/-- **The value of an island owner with the recipe `islandJ`** (Lemma 14.22): fed by the vacuum `ω` whose current
contains the individual range of `ψ`, the owner `J ∘ (ω ⊗ 1)` (shore R) or `J ∘ (1 ⊗ ω)` (shore L) reads `ψ` at every
valid assignment of its port word. -/
theorem islandOwnerJ_eval (I : T.IslandCompletion X s) (ω : ℕ) (hω : ω ∈ T.vacua s) (W : Word)
    (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (Ψ : Expr) (ψ : List ℕ → K) (range : IslandRangeConj T X s I.chart ω W ψ)
    (ws : WordProgram) (ad : IslandAddrs) (fits : ad.Fits ws (X.vacLetter ω) (T.L.strand s) W)
    (hsrc : Ψ.src ws = []) (htgt : Ψ.tgt ws = W)
    (hΨ : ∀ u, Valid T.alphabet.dim W u → Ψ.eval T.alphabet ws u [] = ψ u)
    (e src tgt : ℕ) (he : ws.word e = []) (hs : ws.word src = []) (htg : ws.word tgt = [(X.vacLetter ω,true)])
    (r : List ℕ) (vr : Valid T.alphabet.dim W r) :
    (Expr.comp (islandVacua s e (.coupon ω src tgt)) (islandJ (I.chartRaw ω) (T.strip s) Ψ ad)).eval
      T.alphabet ws r [] = ψ r := by
  have dimN : T.alphabet.dim (X.vacLetter ω) = T.old.dim (X.vacLetter ω) := T.dim_old (X.letterOld s ω hω)
  rw [islandOwner_value (T := T) (s := s) ω (X.vacLetter ω) ws e src tgt _ he hs htg
    (islandJ_src ws (I.chartRaw ω) (T.strip s) Ψ fits) r]
  rw [← I.reconstruct ω hω W old ψ range r (T.valid_old_dim old vr)]
  refine Fintype.sum_equiv (finCongr dimN) _ _ fun t => ?_
  simp only [finCongr_apply,Fin.val_cast]
  rw [T.alphabet_coupon_vacuum hω,
    islandJ_candidate I ω hω W old Ψ ψ ws ad fits hsrc htgt hΨ r vr t.val (dimN ▸ t.isLt)]

end Owner

end SymPlGH.Record.Direct
