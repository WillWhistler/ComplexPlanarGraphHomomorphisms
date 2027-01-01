module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSites
public import SymPlGH.Even.Direct.CircleCutsFirsts

/-!
# The keys of the segment of the word tables as a program

Lemma 14.36, Theorem 14.1 (the programs of the record).

The keys of the segment of the word tables are, core by core, the sites of the word subdivisions of the core followed
by one key without letters (`coreWtKeys`); as a program of the visited cores and the sites of a core
(`coreWtKeysProgram`, `coreWtKeysProgram_run`). The number of the letters of a site is at most the number of the readings of the
word subdivisions of its core, and so at most that of all the cores (`coreStripSites_m_le`, `coreWtKeys_m_le`): the
list of the readings bounds the letters of every key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Bound

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ) (ξS : Ξ)
  (ks : ℕ → List ℕ) (yoff : ℕ → ℕ) (farAt dualAt : ℕ → ℕ → ℕ) {G : Type} (offAt : ℕ → ℕ) (jbAt : ℕ → G)

end Bound

section Keys

variable {H : Type} {G : Type} {X δ : Type}

variable {E : Type} {eE : BitEncoding E} {eX : BitEncoding X} {eK : BitEncoding (ℕ × H × G × ℕ)}

/-- **The keys of the segment as a program**: for every core of `coresP`, its sites of `sitesP` followed by `dummy`. -/
def coreWtKeysProgram (coresP : Program E (List X) eE (listBitEncoding eX))
    (sitesP : Program (X × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding eX eE) (listBitEncoding eK))
    (dummy : ℕ × H × G × ℕ) : Program E (List (ℕ × H × G × ℕ)) eE (listBitEncoding eK) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram coresP
    (EvenProg.appP sitesP (EvenProg.singleProgram (constant _ eK dummy)))

/-- The keys program of the word tables computes the keys. -/
theorem coreWtKeysProgram_run (coresP : Program E (List X) eE (listBitEncoding eX))
    (sitesP : Program (X × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding eX eE) (listBitEncoding eK))
    (dummy : ℕ × H × G × ℕ) (e : E) :
    (coreWtKeysProgram coresP sitesP dummy).run e = (coresP.run e).flatMap fun x => sitesP.run (x, e) ++ [dummy] := by
  simp only [coreWtKeysProgram, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, EvenProg.appP_run, EvenProg.singleProgram_run,
    constant_run]

end Keys

end SymPlGH.Evaluation.Odd.Record
