module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegProgram
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The left lift of a word subdivision read off its key, as a program

Lemma 14.36 (the decoration clause at the left outer identity), Lemma 14.34 (the
postfix tokens), in the labelled frame of Lemma 13.25.

A key of the segment of the word tables carries the offset of its word subdivision and the right lift of its site. The
root token of the subdivision is the first token of the kind `2` at that offset (`stripRootOf`, `stripRootOf_eq`, when
the offsets of the tokens of the kind `2` are distinct). Two tokens before it is the root of the tensor product of the
child and the right outer identity, and the left outer identity is visited at the left lift of its output
(`RowVisit.tensorL`): `permLift (outP (Cc ⊗ id w₂)) ρ`. The program `stripLeftLiftProgram` reads this lift off the key
(`stripLeftLiftProgram_run`), and at a word subdivision of a subterm whose output permutations are read at the root tokens
it is the left lift of the subdivision (`stripLeftLiftProgram_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open EvenProg (SubAt rootAt)

/-! ## The root token at an offset -/

section Root

/-- **The root token of the word subdivision at the offset `o`** among `N` tokens: the first token of the kind `2`
whose offset is `o`. -/
def stripRootOf (N : ℕ) (kindAt offAt : ℕ → ℕ) (o : ℕ) : ℕ :=
  ((List.range N).map fun t => if kindAt t = 2 then offAt t + 1 else 0).idxOf (o + 1)

/-- **The root token at the offset of a token of the kind `2` is that token**, when no other token of the kind `2`
below `N` has its offset. -/
theorem stripRootOf_eq (N : ℕ) (kindAt offAt : ℕ → ℕ) {t : ℕ} (ht : t < N) (hk : kindAt t = 2)
    (hinj : ∀ t' < N, kindAt t' = 2 → offAt t' = offAt t → t' = t) :
    stripRootOf N kindAt offAt (offAt t) = t := by
  unfold stripRootOf List.idxOf
  have hl : t < ((List.range N).map fun t => if kindAt t = 2 then offAt t + 1 else 0).length := by simpa using ht
  rw [List.findIdx_eq hl]
  refine ⟨by simp [hk], fun j hj => ?_⟩
  have hjN : j < N := Nat.lt_trans hj ht
  simp only [List.getElem_map, List.getElem_range, beq_eq_false_iff_ne, ne_eq]
  intro h
  by_cases hkj : kindAt j = 2
  · simp only [hkj, ↓reduceIte] at h
    exact absurd (hinj j hjN hkj (by omega)) (Nat.ne_of_lt hj)
  · simp only [hkj, ↓reduceIte] at h
    omega

end Root

/-! ## The program -/

section Program

variable {H : Type} [Group H] [Fintype H] {E A G : Type} {eE : BitEncoding E} {eA : BitEncoding A}
  (eG : BitEncoding G) (toksP : Program E (List A) eE (listBitEncoding eA))
  (kindP offAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))

/-- The offsets of the tokens of the kind `2`, moved by one, and `0` at the other tokens, as a program. -/
def stripOffsProgram : Program E (List ℕ) eE (listBitEncoding NB) :=
  SymPlGH.Record.Direct.CoreProg.mapWithProgram ((EvenProg.rangeOfProgram eA).comp toksP)
    (ifProgram (EvenProg.isNatProgram (kindP.comp ((projectSecond _ _).fanout (projectFirst _ _))) 2)
      (EvenProg.addP (offAtP.comp ((projectSecond _ _).fanout (projectFirst _ _))) (constant _ NB 1))
      (constant _ NB 0))

/-- Running `stripOffsProgram` gives one plus the offset at tokens tagged `2`, and zero otherwise. -/
theorem stripOffsProgram_run (e : E) :
    (stripOffsProgram toksP kindP offAtP).run e =
      (List.range (toksP.run e).length).map fun t =>
        if kindP.run (e, t) = 2 then offAtP.run (e, t) + 1 else 0 := by
  simp only [stripOffsProgram, SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, Program.comp_run, EvenProg.rangeOfProgram_run, ifProgram_run,
    EvenProg.isNatProgram_run, EvenProg.addP_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  refine List.map_congr_left fun t _ => ?_
  by_cases h : kindP.run (e, t) = 2 <;> simp [h]

/-- **The left lift of the word subdivision of a key, as a program**: the right lift of the key moved back over the
output word of the subterm two tokens before the root token at the offset of the key. -/
def stripLeftLiftProgram : Program ((ℕ × H × G × ℕ) × E) H (prodBitEncoding (stripSiteBits eG) eE) (liftBits H) :=
  let J := prodBitEncoding (stripSiteBits (H := H) eG) eE
  let eP : Program ((ℕ × H × G × ℕ) × E) E J eE := projectSecond _ _
  let oP : Program ((ℕ × H × G × ℕ) × E) ℕ J NB := (projectFirst _ _).comp (projectFirst _ _)
  let ρP : Program ((ℕ × H × G × ℕ) × E) H J (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let tP : Program ((ℕ × H × G × ℕ) × E) ℕ J NB :=
    EvenProg.subP (SymPlGH.Record.Direct.CoreProg.idxOfProgram (EvenProg.addP oP (constant _ NB 1))
      ((stripOffsProgram toksP kindP offAtP).comp eP)) (constant _ NB 2)
  (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun q : H × H => permLift q.1 q.2).comp
    ((outPtP.comp (eP.fanout tP)).fanout ρP)

/-- **The program of the left lift reads the output permutation two tokens before the root token at the offset of the
key.** -/
theorem stripLeftLiftProgram_run (s : ℕ × H × G × ℕ) (e : E) :
    (stripLeftLiftProgram eG toksP kindP offAtP outPtP).run (s, e) =
      permLift (outPtP.run (e, stripRootOf (toksP.run e).length (fun t => kindP.run (e, t))
        (fun t => offAtP.run (e, t)) s.1 - 2)) s.2.1 := by
  simp only [stripLeftLiftProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, EvenProg.subP_run, SymPlGH.Record.Direct.CoreProg.idxOfProgram_run, EvenProg.addP_run,
    constant_run, stripOffsProgram_run, stripRootOf]

/-- **At the key of a word subdivision the program gives its left lift** (`RowVisit.tensorL` at the left outer
identity): where the output permutations of the subterms are read at their root tokens, the root token of the
subdivision is of the kind `2`, lies among the tokens and is the only token of the kind `2` at its offset, the key at
its offset and the right lift `ρ` gives `permLift (outP (Cc ⊗ id w₂)) ρ`. -/
theorem stripLeftLiftProgram_strip {n : ℕ} {S : CouponSignature n} (outP : CExpr S → H) (e : E) {U : CExpr S} {a w : ℕ}
    (hout : ∀ s q v, SubAt U a w s q v → outPtP.run (e, rootAt q s) = outP s) {l : ℕ} {a' b' w₁ w₂ : ℕ × Bool}
    {Cc : CExpr S} {q v : ℕ}
    (hs : SubAt U a w (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
      (CExpr.tensor Cc (CExpr.identity w₂)))) q v)
    (hlt : rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
      (CExpr.tensor Cc (CExpr.identity w₂)))) < (toksP.run e).length)
    (hk : kindP.run (e, rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
      (CExpr.tensor Cc (CExpr.identity w₂))))) = 2)
    (hinj : ∀ t' < (toksP.run e).length, kindP.run (e, t') = 2 →
      offAtP.run (e, t') = offAtP.run (e, rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor
        (CExpr.identity w₁) (CExpr.tensor Cc (CExpr.identity w₂))))) →
      t' = rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
        (CExpr.tensor Cc (CExpr.identity w₂)))))
    (ρ : H) (jb : G) (m : ℕ) :
    (stripLeftLiftProgram eG toksP kindP offAtP outPtP).run
        ((offAtP.run (e, rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
          (CExpr.tensor Cc (CExpr.identity w₂))))), ρ, jb, m), e) =
      permLift (outP (CExpr.tensor Cc (CExpr.identity w₂))) ρ := by
  rw [stripLeftLiftProgram_run]
  dsimp only
  rw [stripRootOf_eq _ _ _ hlt hk hinj]
  have hr : rootAt (q + 1 + 1) (CExpr.tensor Cc (CExpr.identity w₂)) =
      rootAt q (CExpr.comp (CExpr.table l a' b') (CExpr.tensor (CExpr.identity w₁)
        (CExpr.tensor Cc (CExpr.identity w₂)))) - 2 := by
    simp only [rootAt, CExpr.tokens, List.length_append, List.length_singleton]
    omega
  have hsub : SubAt U a w (CExpr.tensor Cc (CExpr.identity w₂)) (q + 1 + 1)
      (v + nVars (CExpr.table (S := S) l a' b') + nVars (CExpr.identity (S := S) w₁)) :=
    SubAt.tens_r (SubAt.compR hs)
  rw [← hr, hout _ _ _ hsub]

end Program

end SymPlGH.Evaluation.Odd.Record
