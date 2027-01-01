module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysP
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments

/-!
# The start of the part of one core in the segment of the word tables, as a program

Lemma 14.36, Theorem 14.1 (the programs of the record).

The segment of the word tables of the island cores is written core by core, every core by its sites and one key without
letters, each key a block of `coreWtWidth` definitions. The part of the core rooted at a token starts after the blocks
of the keys of the cores rooted before the token (`coreWtBaseP`, `coreWtBaseProgram_run`); the number of the agreements of
every block is the number of the readings (`coreWtMP`), and the sites of the core rooted at a token are read off the
cores (`coreWtSitesAtProgram`). The visited cores are listed in the order of their root tokens (`coreDataProgram_pairwise`), so at
the root token of the core `i` the cores rooted before it are the first `i` cores (`coreWtBaseProgram_run_getElem`) and its
sites are those of the core `i` (`coreWtSitesAtProgram_run_getElem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run)

/-! ## The order of the visited cores -/

section Order

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)

/-- The core read at a token is rooted at the token. -/
theorem fst_of_mem_coreAtP {p : ℕ} {e : E} {y : ℕ × ℕ × ℕ × H}
    (hy : y ∈ (coreAtProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run (p, e)) : y.1 = p := by
  rw [coreAtProgram_run] at hy
  split at hy
  · rw [List.mem_singleton.mp hy]
  · simp at hy

/-- **The cores read by the program are listed in the order of their root tokens.** -/
theorem coreDataProgram_pairwise (e : E) :
    ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e).Pairwise fun x y => x.1 < y.1 := by
  simp only [coreDataProgram, flatMapWithProgram_run, Program.comp_run, EvenProg.rangeOfProgram_run]
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [coreAtProgram_run]
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro p p' hpp' y hy y' hy'
    rw [fst_of_mem_coreAtP eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ hy,
      fst_of_mem_coreAtP eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀ hy']
    exact hpp'

end Order

/-! ## The entries of a sorted list at a key -/

section Sorted

variable {α : Type}

/-- **In a list sorted by a key, the entries at the key of the entry `i` are that entry.** -/
theorem filter_key_eq_getElem (key : α → ℕ) (l : List α) (hl : l.Pairwise fun x y => key x < key y) (i : ℕ)
    (hi : i < l.length) : l.filter (fun x => decide (key x = key l[i])) = [l[i]] := by
  have h := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons hi] at h
  have hl' := hl
  rw [← h, List.pairwise_append, List.pairwise_cons] at hl'
  obtain ⟨-, ⟨hlt, -⟩, hcross⟩ := hl'
  generalize hk : key l[i] = k
  have h₁ : (l.take i).filter (fun x => decide (key x = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := hcross a ha l[i] List.mem_cons_self
    simp only [decide_eq_true_eq]
    omega
  have h₂ : (l.drop (i + 1)).filter (fun x => decide (key x = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := hlt a ha
    simp only [decide_eq_true_eq]
    omega
  have e : l.filter (fun x => decide (key x = k)) =
      (l.take i ++ l[i] :: l.drop (i + 1)).filter (fun x => decide (key x = k)) := by rw [h]
  rw [e, List.filter_append, List.filter_cons, h₁, h₂]
  simp [hk]

/-- A map of a list with a test, keeping a list at the entries that pass, is the map of the filtered list. -/
theorem flatMap_ite_eq_flatMap_filter {β : Type} (P : α → Prop) [DecidablePred P] (f : α → List β) :
    ∀ l : List α, (l.flatMap fun a => if P a then f a else []) = (l.filter fun a => decide (P a)).flatMap f
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, flatMap_ite_eq_flatMap_filter P f l, List.filter_cons]
      by_cases h : P a <;> simp [h]

end Sorted

/-! ## The start of the part of a core -/

section Base

variable {H G δ : Type} [Fintype H] {E : Type} {eE : BitEncoding E} {eK : BitEncoding (ℕ × H × G × ℕ)}
  {eδ : BitEncoding δ}
  (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
  (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × G × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding eK))
  (descsP : Program E (List δ) eE (listBitEncoding eδ)) (bP : Program E ℕ eE NB) (dummy : ℕ × H × G × ℕ) (nt : ℕ)

/-- The keys of a core rooted before a token, as a program: its sites and one key `dummy` when its root token is below
the token, nothing otherwise. -/
def coreWtBelowProgram : Program ((ℕ × ℕ × ℕ × H) × (E × ℕ)) (List (ℕ × H × G × ℕ))
    (prodBitEncoding (coreDataBits H) (prodBitEncoding eE NB)) (listBitEncoding eK) :=
  ifProgram (EvenProg.ltP ((projectFirst _ _).comp (projectFirst _ _)) ((projectSecond _ _).comp (projectSecond _ _)))
    (EvenProg.appP (sitesP.comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))))
      (EvenProg.singleProgram (constant _ eK dummy)))
    (constant _ _ [])

/-- The program of the word tables below `p` returns the sites followed by the dummy when the
    position is below `p`, and nothing otherwise. -/
theorem coreWtBelowProgram_run (y : ℕ × ℕ × ℕ × H) (e : E) (p : ℕ) :
    (coreWtBelowProgram sitesP dummy).run (y, (e, p)) = if y.1 < p then sitesP.run (y, e) ++ [dummy] else [] := by
  simp only [coreWtBelowProgram, ifProgram_run, EvenProg.ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, EvenProg.appP_run, EvenProg.singleProgram_run, constant_run]
  by_cases h : y.1 < p <;> simp [h]

/-- **The start of the part of the core rooted at a token, as a program** (Lemma 14.36): the start read by `bP`, then
one block of `coreWtWidth` definitions for every key of the cores rooted before the token, the number of the agreements
of a block being the number of the readings read by `descsP`. -/
def coreWtBaseP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  EvenProg.addP (bP.comp (projectFirst _ _))
    (natMulProgram (lengthProgram (flatMapWithProgram (coresP.comp (projectFirst _ _)) (coreWtBelowProgram sitesP dummy)))
      (EvenProg.addP (EvenProg.addP (lengthProgram (descsP.comp (projectFirst _ _))) (constant _ NB 1)) (constant _ NB nt)))

/-- **The number of the agreements of a block of the segment, as a program**: the number of the readings. -/
def coreWtMP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  lengthProgram (descsP.comp (projectFirst _ _))

/-- The program of the number of descriptors returns the number of descriptors. -/
theorem coreWtMP_run (e : E) (p : ℕ) : (coreWtMP descsP).run (e, p) = (descsP.run e).length := by
  simp [coreWtMP]

/-- **The program of the start reads the blocks of the cores rooted before the token.** -/
theorem coreWtBaseProgram_run (e : E) (p : ℕ) :
    (coreWtBaseP coresP sitesP descsP bP dummy nt).run (e, p) =
      bP.run e + (((coresP.run e).filter fun y => decide (y.1 < p)).flatMap
        fun y => sitesP.run (y, e) ++ [dummy]).length * coreWtWidth (descsP.run e).length nt := by
  simp only [coreWtBaseP, EvenProg.addP_run, natMulProgram_run, lengthProgram_run, flatMapWithProgram_run, Program.comp_run,
    projectFirst_run, constant_run, coreWtBelowProgram_run, coreWtWidth]
  rw [flatMap_ite_eq_flatMap_filter (fun y : ℕ × ℕ × ℕ × H => y.1 < p)]

/-- **At the root token of the core `i` the program reads the start of its part** (the start `bW` of
`routeCoreWt_placed_core`), when the cores are listed in the order of their root tokens. -/
theorem coreWtBaseProgram_run_getElem (e : E) (hpw : (coresP.run e).Pairwise fun x y => x.1 < y.1) {i : ℕ}
    (hi : i < (coresP.run e).length) :
    (coreWtBaseP coresP sitesP descsP bP dummy nt).run (e, ((coresP.run e)[i]).1) =
      bP.run e + (((coresP.run e).take i).flatMap fun y => sitesP.run (y, e) ++ [dummy]).length *
        coreWtWidth (descsP.run e).length nt := by
  rw [coreWtBaseProgram_run, filter_key_lt_eq_take (fun y => y.1) _ hpw i hi]

/-- **The sites of the core rooted at a token, as a program**: the sites of the cores whose root token is the token. -/
def coreWtSitesAtProgram : Program (E × ℕ) (List (ℕ × H × G × ℕ)) (prodBitEncoding eE NB) (listBitEncoding eK) :=
  flatMapWithProgram (coresP.comp (projectFirst _ _))
    (ifProgram (EvenProg.ltP ((projectFirst _ _).comp (projectFirst _ _)) ((projectSecond _ _).comp (projectSecond _ _)))
      (constant _ _ [])
      (ifProgram (EvenProg.ltP ((projectSecond _ _).comp (projectSecond _ _)) ((projectFirst _ _).comp (projectFirst _ _)))
        (constant _ _ [])
        (sitesP.comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))))))

/-- The program of the sites at `p` returns the sites of the cores at position `p`. -/
theorem coreWtSitesAtProgram_run (e : E) (p : ℕ) :
    (coreWtSitesAtProgram coresP sitesP).run (e, p) =
      ((coresP.run e).filter fun y => decide (y.1 = p)).flatMap fun y => sitesP.run (y, e) := by
  simp only [coreWtSitesAtProgram, flatMapWithProgram_run, Program.comp_run, projectFirst_run, ifProgram_run, EvenProg.ltP_run,
    projectSecond_run, constant_run, Program.fanout_run]
  rw [← flatMap_ite_eq_flatMap_filter (fun y : ℕ × ℕ × ℕ × H => y.1 = p)]
  congr 1
  funext y
  by_cases h₁ : y.1 < p
  · simp [h₁, Nat.ne_of_lt h₁]
  · by_cases h₂ : p < y.1
    · simp [h₁, h₂, Nat.ne_of_gt h₂]
    · simp [show y.1 = p by omega]

/-- **At the root token of the core `i` the program reads the sites of the core `i`**, when the cores are listed in
the order of their root tokens. -/
theorem coreWtSitesAtProgram_run_getElem (e : E) (hpw : (coresP.run e).Pairwise fun x y => x.1 < y.1) {i : ℕ}
    (hi : i < (coresP.run e).length) :
    (coreWtSitesAtProgram coresP sitesP).run (e, ((coresP.run e)[i]).1) = sitesP.run ((coresP.run e)[i], e) := by
  rw [coreWtSitesAtProgram_run, filter_key_eq_getElem (fun y => y.1) _ hpw i hi, List.flatMap_singleton]

end Base

end SymPlGH.Evaluation.Odd.Record
