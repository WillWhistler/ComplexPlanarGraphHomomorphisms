module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysP

/-!
# The keys of the segment of the word tables at the word subdivisions listed by their program

Lemma 14.36, Theorem 14.1 (the programs of the record).

A property of the closing key and of every site of every core holds at every key of the segment
(`coreWtKeysProgram_forall`). A site listed by the program of the word subdivisions of a core (`coreStripSitesProgram`) is read at
a token of the kind `2`: its offset, its datum and its length are those of the programs at that token
(`mem_coreStripSitesP`). So when the length program is zero no key has letters (`coreWtKeysProgram_stripSites_m_zero`), and
when the datum of every token of the kind `2` has its first component below a bound that also bounds the closing key,
every key has (`coreWtKeysProgram_stripSites_jb_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section Keys

variable {H G X E : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eK : BitEncoding (ℕ × H × G × ℕ)}

/-- **A property of the closing key and of the sites of every core holds at every key of the segment.** -/
theorem coreWtKeysProgram_forall (coresP : Program E (List X) eE (listBitEncoding eX))
    (sitesP : Program (X × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding eX eE) (listBitEncoding eK))
    (dummy : ℕ × H × G × ℕ) (e : E) (Q : ℕ × H × G × ℕ → Prop) (hd : Q dummy)
    (hs : ∀ y ∈ coresP.run e, ∀ s ∈ sitesP.run (y, e), Q s) :
    ∀ key ∈ (coreWtKeysProgram coresP sitesP dummy).run e, Q key := by
  intro key hkey
  rw [coreWtKeysProgram_run] at hkey
  obtain ⟨y, hy, hky⟩ := List.mem_flatMap.mp hkey
  rcases List.mem_append.mp hky with h | h
  · exact hs y hy key h
  · rw [List.mem_singleton.mp h]
    exact hd

end Keys

section SitePrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

variable {G : Type} (eG : BitEncoding G)
  (offAtP mAtP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (jbP : Program (E × ℕ) G (prodBitEncoding eE NB) eG)

/-- **A listed word subdivision of a core is read at a token of the kind `2`**: its offset, its datum and its length
are those of the programs at the token. -/
theorem mem_coreStripSitesP {y : ℕ × ℕ × ℕ × H} {e : E} {s : ℕ × H × G × ℕ}
    (hs : s ∈ (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (y, e)) :
    ∃ t, kindP.run (e, t) = 2 ∧ s.1 = offAtP.run (e, t) ∧ s.2.2.1 = jbP.run (e, t) ∧
      s.2.2.2 = mAtP.run (e, t) := by
  simp only [coreStripSitesProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, Program.comp_run,
    EvenProg.rangeOfProgram_run] at hs
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hs
  rw [visitStripSiteProgram_run] at hi
  dsimp only at hi
  split_ifs at hi with hc
  · rw [List.mem_singleton] at hi
    subst hi
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨y.2.1 + i, hc.2, rfl, rfl, rfl⟩
  · simp at hi

/-- **No key has letters** when the sites of every core are listed by `coreStripSitesProgram` with the length program
zero at the tokens of the kind `2`, the closing key having none. -/
theorem coreWtKeysProgram_stripSites_m_zero {Xc : Type} {eX : BitEncoding Xc}
    (coresP : Program E (List Xc) eE (listBitEncoding eX))
    (sitesP : Program (Xc × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding eX eE) (listBitEncoding (stripSiteBits eG)))
    (cd : Xc → ℕ × ℕ × ℕ × H)
    (hsites : ∀ y e, sitesP.run (y, e) =
      (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP jbP).run (cd y, e))
    (dummy : ℕ × H × G × ℕ) (hd : dummy.2.2.2 = 0) (e : E) (hm : ∀ t, kindP.run (e, t) = 2 → mAtP.run (e, t) = 0) :
    ∀ key ∈ (coreWtKeysProgram coresP sitesP dummy).run e, key.2.2.2 = 0 := by
  refine coreWtKeysProgram_forall coresP sitesP dummy e (fun s => s.2.2.2 = 0) hd fun y _ s hs => ?_
  rw [hsites] at hs
  obtain ⟨t, hk, -, -, hm'⟩ := mem_coreStripSitesP eE eA toksP tagP startP inPtP outPtP islCP kindP eG offAtP mAtP
    jbP hs
  rw [hm', hm t hk]

/-- **The words read at the keys lie below a bound** when the sites of every core are listed by `coreStripSitesProgram` and
the datum at every token of the kind `2` and the closing key have their first components below the bound. -/
theorem coreWtKeysProgram_stripSites_jb_lt {Xc : Type} {eX : BitEncoding Xc}
    (eG' : BitEncoding (ℕ × Bool)) (jbP' : Program (E × ℕ) (ℕ × Bool) (prodBitEncoding eE NB) eG')
    (coresP : Program E (List Xc) eE (listBitEncoding eX))
    (sitesP : Program (Xc × E) (List (ℕ × H × (ℕ × Bool) × ℕ)) (prodBitEncoding eX eE)
      (listBitEncoding (stripSiteBits eG')))
    (cd : Xc → ℕ × ℕ × ℕ × H)
    (hsites : ∀ y e, sitesP.run (y, e) =
      (coreStripSitesProgram eE eA toksP tagP startP inPtP outPtP islCP kindP eG' offAtP mAtP jbP').run (cd y, e))
    (dummy : ℕ × H × (ℕ × Bool) × ℕ) (n : ℕ) (hd : dummy.2.2.1.1 < n) (e : E)
    (hjb : ∀ t, kindP.run (e, t) = 2 → (jbP'.run (e, t)).1 < n) :
    ∀ key ∈ (coreWtKeysProgram coresP sitesP dummy).run e, key.2.2.1.1 < n := by
  refine coreWtKeysProgram_forall coresP sitesP dummy e (fun s => s.2.2.1.1 < n) hd fun y _ s hs => ?_
  rw [hsites] at hs
  obtain ⟨t, hk, -, hj, -⟩ := mem_coreStripSitesP eE eA toksP tagP startP inPtP outPtP islCP kindP eG' offAtP mAtP
    jbP' hs
  show s.2.2.1.1 < n
  rw [hj]
  exact hjb t hk

end SitePrograms

end SymPlGH.Evaluation.Odd.Record
