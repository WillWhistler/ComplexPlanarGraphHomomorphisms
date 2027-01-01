module

public import SymPlGH.Evaluation.Odd.Record.UnionLabP
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysSites

/-!
# The labels of the unions at the keys of the word subdivisions

Lemma 14.36 (the decoration clause: the fibre `{τ = k}` of the top label of the
second arm), Theorem 14.1 and Lemma 14.36 (the programs of the record).

A word subdivision listed by the program of the sites of a core is read at a token of the kind `2`, and the descriptor
of its top label, at that token and its right lift, is among the descriptors of the top labels of the core
(`mem_coreStripSitesP_top`). So every key of the segment of the word tables of the island cores other than the closing
keys is the key of such a token (`coreWtKeysProgram_mem_top`), and when the tokens of the kind `2` have distinct offsets the
label read off the key by `unionLabProgram` is, at every tuple, the label of the descriptor of the top label at that token
(`unionLabP_withTops_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section Sites

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)

/-- **A listed word subdivision of a core is read at a token of the kind `2` whose top label is described**: its
offset is that of the token, and the descriptor of the core, the token and the right lift of the site is among the
descriptors of the top labels of the core. -/
theorem mem_coreStripSitesP_top {y : ℕ × ℕ × ℕ × H} {e : E} {s : ℕ × H × G × ℕ}
    (hs : s ∈ (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e)) :
    ∃ t, kindP.run (e, t) = 2 ∧ s.1 = offAtP.run (e, t) ∧
      (y.1, t, s.2.1) ∈ (coreTopDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run (y, e) := by
  simp only [coreStripSitesProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run] at hs
  obtain ⟨i, hi, hsi⟩ := List.mem_flatMap.mp hs
  rw [visitStripSiteProgram_run] at hsi
  dsimp only at hsi
  split_ifs at hsi with hc
  · rw [List.mem_singleton] at hsi
    subst hsi
    have hk : kindP.run (e, y.2.1 + i) = 2 := by
      rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.2
    refine ⟨y.2.1 + i, hk, rfl, ?_⟩
    simp only [coreTopDescsProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
      EvenProg.rangeOfProgram_run]
    refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
    rw [visitTopProgram_run]
    simp only [hc, ↓reduceIte, List.mem_singleton]
  · simp at hsi

/-- **Every key other than the closing keys is the key of a described token of the kind `2`**: when the sites of
every core are listed by `coreStripSitesProgram`, a key whose offset is not that of the closing key is read at a token of
the kind `2` of a core, at its offset, and the descriptor of the core, the token and the lift of the key is among the
descriptors of the top labels of the cores. -/
theorem coreWtKeysProgram_mem_top (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
    (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
      (listBitEncoding (stripSiteBits eG)))
    (hsites : ∀ y e, sitesP.run (y, e) =
      (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e))
    (dummy : ℕ × H × G × ℕ) (e : E) {a : ℕ × H × G × ℕ} (ha : a ∈ (coreWtKeysProgram coresP sitesP dummy).run e)
    (h0 : a.1 ≠ dummy.1) :
    ∃ p t, kindP.run (e, t) = 2 ∧ a.1 = offAtP.run (e, t) ∧
      (p, t, a.2.1) ∈ (coresP.run e).flatMap fun y =>
        (coreTopDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run (y, e) := by
  rw [coreWtKeysProgram_run] at ha
  obtain ⟨y, hy, hky⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp hky with h | h
  · rw [hsites] at h
    obtain ⟨t, hk, hoff, hd⟩ := mem_coreStripSitesP_top eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP
      jbP h
    exact ⟨y.1, t, hk, hoff, List.mem_flatMap.mpr ⟨y, hy, hd⟩⟩
  · rw [List.mem_singleton.mp h] at h0
    exact absurd rfl h0

end Sites

section Labels

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {E A G Ctx : Type} {eE : BitEncoding E}
  {eA : BitEncoding A} {bits : BitEncoding Ctx} (eG : BitEncoding G)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (kindP offAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (ctxP : Program E Ctx eE bits)
  (BaseP : Program Ctx ℕ bits NB) (tP : Program Ctx (List (ℕ × ℕ × H)) bits (listBitEncoding (topDescBits H)))

omit [Group H] in
/-- **At the offset of a token of the kind `2` the program of the label gives the place of its top label** at the
token and the lift, when the tokens of the kind `2` have distinct offsets. -/
theorem unionLabProgram_tok (e : E) {t : ℕ} (hlt : t < (toksP.run e).length) (hk : kindP.run (e, t) = 2)
    (hinj : ∀ t' < (toksP.run e).length, kindP.run (e, t') = 2 → offAtP.run (e, t') = offAtP.run (e, t) → t' = t)
    (ρ : H) (jb : G) (m : ℕ) :
    (unionLabProgram eG toksP kindP offAtP ctxP BaseP tP).run ((offAtP.run (e, t), ρ, jb, m), e) =
      BaseP.run (ctxP.run e) + topPosTR (tP.run (ctxP.run e)) t ρ := by
  rw [unionLabProgram_run]
  dsimp only
  rw [stripRootOf_eq _ _ _ hlt hk hinj]

variable {q r : ℕ} {arity : Ctx → ℕ} {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

end Labels

/-! ## The labels of the unions at the keys -/

section Keys

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {E A Ctx : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  {bits : BitEncoding Ctx} (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)
  (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
  (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (stripSiteBits eG)))
  (dummy : ℕ × H × G × ℕ) (ctxP : Program E Ctx eE bits) (BaseP : Program Ctx ℕ bits NB)
  (tP : Program Ctx (List (ℕ × ℕ × H)) bits (listBitEncoding (topDescBits H)))
  {q r : ℕ} {arity : Ctx → ℕ} {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

end Keys

end SymPlGH.Evaluation.Odd.Record
