module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportIsland
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments

/-!
# The program of the block of an island core

Lemma 14.37, Lemma 14.36 (the support of an island core is the union
of the fibres of its closure reading, of its input letter and of the direction fibres of its enlarged root; the output
class at a column and a class is that of the enlarged root), Lemma 14.36 (the supports are
computed bottom-up in polynomial time).

The block of an island core (`coreLeafBlock`) is read off a list of triples at every column and the index `βU` of the
root block of its segment. The fibres of the two readings of a core sit after a base and the fibres of the earlier
readings, at the code of the value: so the triples of a core are the triples at the codes of the values shifted by two
offsets (`coreTriples_shift`). This file makes the block a program:

* `coreLeafPieceProgram`, `coreLeafBlockP`, `coreLeafBlockProgram_run`: **the block of an island core as a program**, from a
  program of the triples at the codes at a column, two programs of the offsets and a program of `βU`; its output has
  the width of a row and is a block of unions (`length_coreLeafBlockP_run`, `coreLeafBlockProgram_run_unions`);
* `coreTriplesTabProgram`, `coreTriplesTabProgram_run`: the triples at the codes read from a fixed finite table at a finite key
  read off the input;
* `coreLeafBlockP_run_eq`: **the program runs the block of the core** at the triples of `coreTriples` shifted by the
  offsets, when the table at the key holds those triples;
* `filter_key_lt_succ_eq_take`, `coreBaseProgram_run_succ`, `coreRootBaseProgram`, `coreRootBaseProgram_run`: the index of the root
  block of the segment of a visited core, as a program: the index of the segments of the cores rooted at or before
  its root token (`coreBaseProgram` one token later) less the width of a block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Summation (FoldDef FoldDefs foldDefBits foldDefsBits)
open EvenProg (SubAt rootAt addP addP_run subP subP_run consP consP_run singleProgram singleProgram_run)

/-! ## The triples of a core shifted by the offsets of its readings -/

section Shift

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)

/-- **The triples of a core at shifted fibre indices**: when the fibres of the values of the closure reading and of
the input letter are at the indices `b₁ + clIdx a` and `b₂ + selIdx s`, the triples are those at `clIdx`, `selIdx`
with their two indices shifted by `b₁` and `b₂`. -/
theorem coreTriples_shift {α β : Type} (b₁ b₂ : ℕ) (clVals : List α) (clIdx : α → ℕ) (clT : α → P.LEntry)
    (selVals : List β) (selIdx : β → ℕ) (tyL : β → Σ a : Fin R.letters, Fin (R.readerCount a)) (col : Fin M.blocks) :
    coreTriples P Rd clVals (fun a => b₁ + clIdx a) clT selVals (fun s => b₂ + selIdx s) tyL col =
      (coreTriples P Rd clVals clIdx clT selVals selIdx tyL col).map fun x => (b₁ + x.1, b₂ + x.2.1, x.2.2) := by
  simp only [coreTriples, List.map_flatMap, List.map_map]
  rfl

end Shift

/-! ## The block of an island core as a program -/

section Program

variable {I : Type} {eI : BitEncoding I} {r₀ : ℕ} (nb nP nC : ℕ)

/-- The encoding of a triple: the two fibre indices and a label of the directions. -/
abbrev coreTripleBits : BitEncoding (ℕ × ℕ × Fin nP) := prodBitEncoding NB (prodBitEncoding NB (finBitEncoding nP))

/-- **The piece of a triple** at a column: the fibre of the closure reading after `b₁`, the fibre of the input letter
after `b₂` and the direction fibre of the label of the triple in the root block at the index read by `βP`. -/
def coreLeafPieceProgram (b₁P b₂P βP : Program I ℕ eI NB) :
    Program ((ℕ × ℕ × Fin nP) × (Fin nb × I)) (List ℕ)
      (prodBitEncoding (coreTripleBits nP) (prodBitEncoding (finBitEncoding nb) eI)) (listBitEncoding NB) :=
  consP (addP (b₁P.comp ((projectSecond _ _).comp (projectSecond _ _))) ((projectFirst _ _).comp (projectFirst _ _)))
    (consP (addP (b₂P.comp ((projectSecond _ _).comp (projectSecond _ _)))
        ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))
      (singleProgram (addP (addP (βP.comp ((projectSecond _ _).comp (projectSecond _ _))) (constant _ NB nb))
        ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) NB
            fun z => (z.1 : ℕ) * nP + z.2).comp
          (((projectFirst _ _).comp (projectSecond _ _)).fanout
            ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))))))

/-- The leaf piece program computes the piece. -/
@[simp] theorem coreLeafPieceProgram_run (b₁P b₂P βP : Program I ℕ eI NB) (x : ℕ × ℕ × Fin nP) (col : Fin nb) (i : I) :
    (coreLeafPieceProgram nb nP b₁P b₂P βP).run (x, (col, i)) =
      [b₁P.run i + x.1, b₂P.run i + x.2.1, βP.run i + nb + ((col : ℕ) * nP + x.2.2)] := by
  simp [coreLeafPieceProgram]

/-- **The block of an island core as a program** (Lemmas 14.36 and 14.37): at a column the union over the
triples read by `trProgram` at the column of the pieces of the triples shifted by the offsets read by `b₁P` and `b₂P`; at a
column and a class the output class of the root block at the index read by `βP`. -/
def coreLeafBlockP
    (trProgram : Program (Fin nb × I) (List (ℕ × ℕ × Fin nP)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program I ℕ eI NB) : Program I (FoldDefs r₀) eI (foldDefsBits r₀) :=
  unionsBlockProgram nb 0 nC (mapWithProgram trProgram (coreLeafPieceProgram nb nP b₁P b₂P βP))
    (constant _ (listBitEncoding (listBitEncoding NB)) []) (outClsProgram nb nP nC βP)

/-- **The program runs the block of the core** at the triples read by `trProgram` shifted by the offsets and at the index
read by `βP`. -/
theorem coreLeafBlockProgram_run
    (trProgram : Program (Fin nb × I) (List (ℕ × ℕ × Fin nP)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program I ℕ eI NB) (i : I) :
    (coreLeafBlockP (r₀ := r₀) nb nP nC trProgram b₁P b₂P βP).run i =
      coreLeafBlock nb nP nC
        (fun col => (trProgram.run (col, i)).map fun x => (b₁P.run i + x.1, b₂P.run i + x.2.1, x.2.2)) (βP.run i) := by
  rw [coreLeafBlockP, unionsBlockProgram_run, coreLeafBlock]
  congr 1
  · funext col
    simp only [mapWithProgram_run, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, coreLeafPieceProgram_run]
  · funext col r
    exact r.elim0

/-- The output of the program has the width of a row. -/
theorem length_coreLeafBlockP_run
    (trProgram : Program (Fin nb × I) (List (ℕ × ℕ × Fin nP)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program I ℕ eI NB) (i : I) :
    ((coreLeafBlockP (r₀ := r₀) nb nP nC trProgram b₁P b₂P βP).run i).length = rowWidth nb nC := by
  rw [coreLeafBlockProgram_run]
  exact length_coreLeafBlock nb nP nC _ _

/-- The output of the program is a block of unions. -/
theorem coreLeafBlockProgram_run_unions
    (trProgram : Program (Fin nb × I) (List (ℕ × ℕ × Fin nP)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program I ℕ eI NB) (i : I) :
    ∀ df ∈ (coreLeafBlockP (r₀ := r₀) nb nP nC trProgram b₁P b₂P βP).run i, df.2 = none := by
  rw [coreLeafBlockProgram_run]
  exact coreLeafBlock_unions nb nP nC _ _

variable {K : Type} [DecidableEq K] (eK : BitEncoding K)

/-- The keys of the table of the triples: a key and a column. -/
def coreTripleKeys (keys : List K) : List (K × Fin nb) :=
  keys.flatMap fun k => (List.finRange nb).map fun col => (k, col)

/-- **The triples at the codes, read from a fixed finite table**: at a column, the value of the table `raw` at the
key read by `keyP` and the column; nothing at a key outside the table. -/
def coreTriplesTabProgram (keyP : Program I K eI eK) (keys : List K) (raw : K → Fin nb → List (ℕ × ℕ × Fin nP)) :
    Program (Fin nb × I) (List (ℕ × ℕ × Fin nP)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (coreTripleBits nP)) :=
  (fixedFiniteValueTableProgram (prodBitEncoding eK (finBitEncoding nb)) (listBitEncoding (coreTripleBits nP))
      (coreTripleKeys nb keys) (fun p => raw p.1 p.2) []).comp
    ((keyP.comp (projectSecond _ _)).fanout (projectFirst _ _))

/-- The table reads the triples at the key of the input, when the key is in the table. -/
theorem coreTriplesTabProgram_run (keyP : Program I K eI eK) (keys : List K) (raw : K → Fin nb → List (ℕ × ℕ × Fin nP))
    (i : I) (hk : keyP.run i ∈ keys) (col : Fin nb) :
    (coreTriplesTabProgram nb nP eK keyP keys raw).run (col, i) = raw (keyP.run i) col := by
  simp only [coreTriplesTabProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  simp only [coreTripleKeys, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨_, hk, col, rfl⟩

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)

/-- **The program runs the block of an island core** (Lemmas 14.36 and 14.37): when the key read off the
input is in the table and the table at the key holds the triples of the core at the codes `clIdx`, `selIdx` of the
values, the offsets programs read `b₁` and `b₂` and the program of the root block reads `βU`, the program runs the
block of the core at the triples whose fibres are at `b₁ + clIdx a` and `b₂ + selIdx s`. -/
theorem coreLeafBlockP_run_eq {α β : Type} (keyP : Program I K eI eK) (keys : List K)
    (raw : K → Fin M.blocks → List (ℕ × ℕ × Fin (coreDirN P))) (b₁P b₂P βP : Program I ℕ eI NB) (i : I)
    (hk : keyP.run i ∈ keys) (clVals : List α) (clIdx : α → ℕ) (clT : α → P.LEntry) (selVals : List β)
    (selIdx : β → ℕ) (tyL : β → Σ a : Fin R.letters, Fin (R.readerCount a))
    (hraw : ∀ col, raw (keyP.run i) col = coreTriples P Rd clVals clIdx clT selVals selIdx tyL col)
    (b₁ b₂ βU : ℕ) (hb₁ : b₁P.run i = b₁) (hb₂ : b₂P.run i = b₂) (hβ : βP.run i = βU) :
    (coreLeafBlockP (r₀ := r₀) M.blocks (coreDirN P) nC (coreTriplesTabProgram M.blocks (coreDirN P) eK keyP keys raw) b₁P
        b₂P βP).run i =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd clVals (fun a => b₁ + clIdx a) clT selVals (fun s => b₂ + selIdx s) tyL) βU := by
  rw [coreLeafBlockProgram_run, hb₁, hb₂, hβ]
  congr 1
  funext col
  rw [coreTriplesTabProgram_run M.blocks _ eK keyP keys raw i hk col, hraw col, coreTriples_shift]

end Program

/-! ## The index of the root block of the segment of a visited core -/

/-- **In a list sorted by a key, the entries with a key at most that of the entry `i` are the first `i + 1`
entries.** -/
theorem filter_key_lt_succ_eq_take {α : Type} (key : α → ℕ) : ∀ (l : List α), l.Pairwise (fun x y => key x < key y) →
    ∀ (i : ℕ) (hi : i < l.length), l.filter (fun x => decide (key x < key l[i] + 1)) = l.take (i + 1)
  | [], _, _, hi => absurd hi (by simp)
  | x :: l, hl, 0, _ => by
      rw [List.pairwise_cons] at hl
      simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, List.filter_cons, Nat.lt_succ_self,
        decide_true, ↓reduceIte, List.cons.injEq, true_and, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
      exact fun y hy => hl.1 y hy
  | x :: l, hl, i + 1, hi => by
      rw [List.pairwise_cons] at hl
      have hi' : i < l.length := by simpa using hi
      have hx : key x < key l[i] + 1 := Nat.lt_succ_of_lt (hl.1 _ (List.getElem_mem hi'))
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons, hx, decide_true, ↓reduceIte]
      rw [filter_key_lt_succ_eq_take key l hl.2 i hi']

section RootBase

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (nb nP nC : ℕ)

/-- **The program of the index of the segments one token later gives the index after the segment of a core**: at the
token after the root token of the core `i` of the walk, the index `β` plus the lengths of the segments of the cores up
to the core `i` (`placeBase` at `i + 1`). -/
theorem coreBaseProgram_run_succ {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (leafL : ℕ → Bool) (e : E) (β : ℕ) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) (i : ℕ) (hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length) :
    (coreBaseProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).run
        ((e, β), ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1 + 1) =
      placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL)) (visitedCores inProgram outP carries island c ρ₀ σ₀)
        β (i + 1) := by
  simp only [coreBaseProgram, EvenProg.addP_run, Program.comp_run, projectFirst_run, projectSecond_run, naturalListSum_run,
    SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, coreBelowProgram_run]
  rw [coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c hlen Ht
    hcore, List.flatMap_map]
  rw [flatMap_cond_eq_map_filter
      (fun x : ℕ × CExpr S × ℕ × H => x.1 < ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1 + 1),
    filter_key_lt_succ_eq_take (fun x => x.1) _ (pairwise_visitedCores inProgram outP carries island c ρ₀ σ₀) i hi,
    placeBase]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island
    (List.mem_of_mem_take hx)
  have hT := htok cl x.2.1 q v hsub hisl
  rw [← ha] at hT
  simp only [coreLenAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact coreSegLenProgram_run eE eA toksP tagP startP offP islCP inPtP outPtP nb nP nC inProgram outP carries leafL e _ _ _ _ rfl
    (by rw [hlen]; exact subAt_tokens_le hU) hT

/-- **The index of the root block of the segment of the core rooted at a token, as a program**: at an environment and
a site `(t, off, ρ, σ)`, the index of the segments of the cores rooted at or before `t` (`coreBaseProgram` at `t + 1`, from
the index read by `β₀P`) less the width of a block. -/
def coreRootBaseProgram {Y : Type} {eY : BitEncoding Y} (β₀P : Program E ℕ eE NB) :
    Program (E × (ℕ × Y)) ℕ (prodBitEncoding eE (prodBitEncoding NB eY)) NB :=
  subP ((coreBaseProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC).comp
      (((projectFirst _ _).fanout (β₀P.comp (projectFirst _ _))).fanout
        (addP ((projectFirst _ _).comp (projectSecond _ _)) (constant _ NB 1))))
    (constant _ NB (coreWidth nb nP nC))

/-- **The program of the root block reads the index of the root block of the segment of a visited core**: at the root
token of the core `i` of the walk, the index of its segment after the earlier ones (`placeBase` at `i`) plus the length
of its segment less the width of a block. -/
theorem coreRootBaseProgram_run {n : ℕ} {S : CouponSignature n} {Y : Type} {eY : BitEncoding Y} (β₀P : Program E ℕ eE NB)
    (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (leafL : ℕ → Bool) (e : E)
    (c : CExpr S) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) (i : ℕ) (hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length) (y : Y) :
    (coreRootBaseProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC (eY := eY) β₀P).run
        (e, (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1, y)) =
      placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL)) (visitedCores inProgram outP carries island c ρ₀ σ₀)
          (β₀P.run e) i +
        coreWidth nb nP nC *
          evalVisits carries (isLeafC leafL) ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 -
        coreWidth nb nP nC := by
  simp only [coreRootBaseProgram, subP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    addP_run, constant_run]
  rw [coreBaseProgram_run_succ eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP carries
    island leafL e _ c hlen Ht hcore htok i hi]
  simp only [placeBase, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, coreSegLen,
    Nat.add_assoc]

end RootBase

end SymPlGH.Evaluation.Odd.Record
