module

public import SymPlGH.Even.Direct.Route.RouteFIPrograms
public import SymPlGH.Even.Direct.RouteStrip.RouteStripJb
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysSites

/-!
# The word subdivisions of the island cores at the words of their word tables, on the paired environment

See Lemma 14.36 (at a word subdivision the strip coupons enter the fold through the diagonal of their
turns, not through letters of their keys; the key of a word subdivision is the node read at its word table) and
Lemma 14.37.

The word subdivisions of the visited cores are listed by `coreStripSitesProgram` on the environment of the walk paired with
the context (`routeFISitesJP`), with no letter at any subdivision and, as its word, the node read at the word table of
the subdivision (`routeStripJbAt`) when it is a node of the program of the context, the first node otherwise
(`routeFIStripJbProgram`). So the listing is `coreStripSitesProgram` at its own programs (`routeFISitesJP_run`), its word at a
subdivision is `routeStripJbAt` whenever that is a node (`routeFIStripJbProgram_eq`), no key has letters
(`routeFISitesJP_keys_m`, `routeFISitesJ_hm0`, `routeFISitesJ_hm`), and the word read at every key is a node of the
program (`routeFISitesJP_keys_jb`, `routeFISitesJP_core_jb`, `routeFISitesJ_hjb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run ltP ltP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Sites

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {I : Type} (eI : BitEncoding I) (lenP : Program I ℕ eI NB) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

set_option hygiene false in
/-- The encoding of the paired environments. -/
local notation "PB2" => prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)

/-- **The word of a word subdivision** on the paired environment: the node read at the word table of the
subdivision rooted at the token (`routeStripJbProgram`) when it is below the bound of the context, the first node
otherwise. -/
def routeFIStripJbProgram : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) (ℕ × Bool) (prodBitEncoding PB2 NB)
    (prodBitEncoding NB BB) :=
  ifProgram (ltP ((projectFirst _ _).comp (pairAtProgram eI _ (EvenProg.routeStripJbProgram Tb LB Gl R₀ H d)))
      (lenP.comp ((projectFirst _ _).comp (projectFirst _ _))))
    (pairAtProgram eI _ (EvenProg.routeStripJbProgram Tb LB Gl R₀ H d)) (constant _ (prodBitEncoding NB BB) (0, false))

omit [Group H] in
/-- Running the strip subdivision program returns the subdivision when it fits the length. -/
theorem routeFIStripJbProgram_run (e : I × WEnvL Tb Gl R₀ H d) (t : ℕ) :
    (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run (e, t) =
      if (EvenProg.routeStripJbAt LB e.2 t).1 < lenP.run e.1 then EvenProg.routeStripJbAt LB e.2 t else (0, false) := by
  simp [routeFIStripJbProgram]

omit [Group H] in
/-- **At a node of the program the word is the node read at the word table of the subdivision.** -/
theorem routeFIStripJbProgram_eq (e : I × WEnvL Tb Gl R₀ H d) (t : ℕ)
    (h : (EvenProg.routeStripJbAt LB e.2 t).1 < lenP.run e.1) :
    (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run (e, t) = EvenProg.routeStripJbAt LB e.2 t := by
  rw [routeFIStripJbProgram_run]
  simp only [h, ↓reduceIte]

omit [Group H] in
/-- **The word of every word subdivision is a node** when the program of the context has a node. -/
theorem routeFIStripJbProgram_lt (e : I × WEnvL Tb Gl R₀ H d) (t : ℕ) (hn : 0 < lenP.run e.1) :
    ((routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run (e, t)).1 < lenP.run e.1 := by
  rw [routeFIStripJbProgram_run]
  split_ifs with h
  · exact h
  · exact hn

/-- **The word subdivisions of a visited core at the words of their word tables** on the paired environment
(`coreStripSitesProgram` at the tests and kinds of `fiSitesP`, with no letter and the word `routeFIStripJbProgram`). -/
abbrev routeFISitesJP : Program ((ℕ × ℕ × ℕ × H) × (I × WEnvL Tb Gl R₀ H d)) (List (ℕ × H × (ℕ × Bool) × ℕ))
    (prodBitEncoding (coreDataBits H) PB2) (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))) :=
  coreStripSitesProgram (H := H) PB2 ctokenBits (pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d)) (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) (pairAtProgram eI _ islCP)
    (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) (prodBitEncoding NB BB)
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0) (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)

/-- **The listing is `coreStripSitesProgram` at its programs** (the premise `hsites`, at the identity of the cores). -/
theorem routeFISitesJP_run (y : ℕ × ℕ × ℕ × H) (e : I × WEnvL Tb Gl R₀ H d) :
    (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP).run (y, e) =
      (coreStripSitesProgram (H := H) PB2 ctokenBits (pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d))
        (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d)) (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d))
        (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
        (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) (pairAtProgram eI _ islCP)
        (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) (prodBitEncoding NB BB)
        (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0)
        (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)).run (id y, e) :=
  rfl

omit [Group H] in
/-- **The offsets of the listing are the offsets of the word nodes before the subterms** (`routeOffAt`). -/
theorem routeFISitesJ_off (e : I × WEnvL Tb Gl R₀ H d) (t : ℕ) :
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)).run (e, t) = EvenProg.routeOffAt (LB := LB) e.2 t := by
  rw [pairAtProgram_run, fiOffAtProgram_run]
  rfl

/-- **No key of the segment of the word tables of the island cores has letters** (Lemma 14.36). -/
theorem routeFISitesJP_keys_m
    (coresP : Program (I × WEnvL Tb Gl R₀ H d) (List (ℕ × ℕ × ℕ × H)) PB2 (listBitEncoding (coreDataBits H)))
    (e : I × WEnvL Tb Gl R₀ H d) :
    ∀ a ∈ (coreWtKeysProgram coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP)
      (0, 1, (0, false), 0)).run e, a.2.2.2 = 0 :=
  coreWtKeysProgram_stripSites_m_zero PB2 ctokenBits (pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d)) (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) (pairAtProgram eI _ islCP)
    (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) (prodBitEncoding NB BB)
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0) (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)
    coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) id
    (routeFISitesJP_run Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0) rfl e
    (fun _ _ => rfl)

/-- **The word read at every key is a node of the program** when the program of the context has a node. -/
theorem routeFISitesJP_keys_jb
    (coresP : Program (I × WEnvL Tb Gl R₀ H d) (List (ℕ × ℕ × ℕ × H)) PB2 (listBitEncoding (coreDataBits H)))
    (e : I × WEnvL Tb Gl R₀ H d) (hn : 0 < lenP.run e.1) :
    ∀ a ∈ (coreWtKeysProgram coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP)
      (0, 1, (0, false), 0)).run e, a.2.2.1.1 < lenP.run e.1 :=
  coreWtKeysProgram_stripSites_jb_lt PB2 ctokenBits (pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d)) (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d))
    (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) (pairAtProgram eI _ islCP)
    (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP))
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0) (prodBitEncoding NB BB)
    (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)
    coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) id
    (routeFISitesJP_run Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP) (0, 1, (0, false), 0)
    (lenP.run e.1) hn e (fun t _ => routeFIStripJbProgram_lt Tb LB Gl R₀ H d eI lenP e t hn)

/-- **The word read at every key of one core is a node of the program** when the program of the context has a
node. -/
theorem routeFISitesJP_core_jb (y : ℕ × ℕ × ℕ × H) (e : I × WEnvL Tb Gl R₀ H d) (hn : 0 < lenP.run e.1) :
    ∀ a ∈ coreWtKeys ((routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP).run (y, e)) 1,
      a.2.2.1.1 < lenP.run e.1 := by
  intro a ha
  unfold coreWtKeys at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨t, -, -, hj, -⟩ := mem_coreStripSitesP _ _ _ _ _ _ _ _ _ _ _ _ _ h
    rw [hj]
    exact routeFIStripJbProgram_lt Tb LB Gl R₀ H d eI lenP e t hn
  · rw [List.mem_singleton.mp h]
    exact hn

variable {Ctx : Type} {eC : BitEncoding Ctx} (EP : Program Ctx (I × WEnvL Tb Gl R₀ H d) eC PB2)
  (coresP : Program (I × WEnvL Tb Gl R₀ H d) (List (ℕ × ℕ × ℕ × H)) PB2 (listBitEncoding (coreDataBits H)))

/-- **No key has letters, at every context** (the premise `hm0`). -/
theorem routeFISitesJ_hm0 :
    ∀ x, ∀ a ∈ (coreWtKeysProgram coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP)
      (0, 1, (0, false), 0)).run (EP.run x), a.2.2.2 = 0 := fun x =>
  routeFISitesJP_keys_m Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP coresP (EP.run x)

/-- **The letters of every key are at most the readings** (the hypothesis `hm`): there are none. -/
theorem routeFISitesJ_hm {δ : Type} {eδ : BitEncoding δ}
    (descsP : Program (I × WEnvL Tb Gl R₀ H d) (List δ) PB2 (listBitEncoding eδ)) :
    ∀ x, ∀ a ∈ (coreWtKeysProgram coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP)
      (0, 1, (0, false), 0)).run (EP.run x), a.2.2.2 ≤ (descsP.run (EP.run x)).length := fun x a ha => by
  rw [routeFISitesJP_keys_m Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP coresP (EP.run x) a ha]
  exact Nat.zero_le _

/-- **The word read at every key is a node of the program** (the hypothesis `hjb`), at a bound of the nodes read off
the context of the paired environment. -/
theorem routeFISitesJ_hjb (N : Ctx → ℕ) (hN : ∀ x, lenP.run (EP.run x).1 = N x) (hpos : ∀ x, 0 < N x) :
    ∀ x, ∀ a ∈ (coreWtKeysProgram coresP (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP)
      (0, 1, (0, false), 0)).run (EP.run x), a.2.2.1.1 < N x := fun x a ha => by
  rw [← hN x]
  exact routeFISitesJP_keys_jb Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP coresP (EP.run x)
    (by rw [hN x]; exact hpos x) a ha

end Sites

end SymPlGH.Record.Direct
