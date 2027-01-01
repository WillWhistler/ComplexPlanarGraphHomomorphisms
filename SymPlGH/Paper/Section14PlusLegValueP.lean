module

public import SymPlGH.Paper.Section14PlusLegValue
public import SymPlGH.Paper.Section14PlusLegWalkP
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The coordinate of the front of a disc at an index, as a program (proof of Lemma 14.36)

The index maps read by the walk become index maps as data by a program (`legConvP`); the origin of an index is a fold
over them read from the innermost (`legOriginP`), whose states grow by at most the size of the map read; the coordinate
is then read at the origin (`legFvP`, `legFvP_run`). With `frontVarsAt_legOrigin` the program prints the coordinates of
the fronts at the indices asked.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run isNatProgram
  isNatProgram_run ltP ltP_run)

/-! ## Index maps and origins as numbers -/

/-- An index map as numbers: `(0, a, 0, 0)` a shift by `a`, `(1, k, n, c)` the insertion of `n` coordinates after `k`
letters at the level `c`. -/
def legEncD : LegPDesc → ℕ × ℕ × ℕ × ℕ
  | .inl a => (0, a, 0, 0)
  | .inr (k, n, c) => (1, k, n, c)

/-- An origin as numbers: `(false, m, 0)` the index `m` of the outermost front, `(true, c, i)` the reader `i` at the
level `c`. -/
def legEncO : LegOrigin → Bool × ℕ × ℕ
  | .inl m => (false, m, 0)
  | .inr (c, i) => (true, c, i)

/-- One index map read backwards on an origin, as numbers. -/
def legOStepN (o : Bool × ℕ × ℕ) (d : ℕ × ℕ × ℕ × ℕ) : Bool × ℕ × ℕ :=
  if o.1 then o
  else if d.1 = 0 then (false, o.2.1 + d.2.1, 0)
  else if o.2.1 < d.2.1 then (false, o.2.1, 0)
  else if o.2.1 < d.2.1 + d.2.2.1 then (true, d.2.2.2, o.2.1 - d.2.1)
  else (false, o.2.1 - d.2.2.1, 0)

theorem legEncO_step (d : LegPDesc) (o : LegOrigin) :
    legEncO (legOriginStep d o) = legOStepN (legEncO o) (legEncD d) := by
  rcases o with m | ⟨c, i⟩
  · rcases d with a | ⟨k, n, c⟩
    · rfl
    · by_cases h1 : m < k <;> by_cases h2 : m < k + n <;>
        simp [legOriginStep, legEncD, legOStepN, legEncO, h1, h2]
  · rfl

theorem legEncO_originOf (ds : List LegPDesc) (m : ℕ) :
    legEncO (legOriginOf ds m) = ((ds.map legEncD).reverse).foldl legOStepN (false, m, 0) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [legOriginOf, List.foldr_cons, List.map_cons, List.reverse_cons, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [legEncO_step, ih]

/-! ## The programs -/

abbrev legDB : BitEncoding (ℕ × ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))
abbrev legOB : BitEncoding (Bool × ℕ × ℕ) := prodBitEncoding BB (prodBitEncoding NB NB)

/-- One index map read backwards on an origin, as a program. -/
def legOStepP : Program ((Bool × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) (Bool × ℕ × ℕ) (prodBitEncoding legOB legDB) legOB :=
  let o := projectFirst legOB legDB
  let d := projectSecond legOB legDB
  let flag := (projectFirst BB _).comp o
  let m := (projectFirst NB NB).comp ((projectSecond BB _).comp o)
  let t := (projectFirst NB _).comp d
  let a := (projectFirst NB _).comp ((projectSecond NB _).comp d)
  let n := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp d))
  let c := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp d))
  let mk := fun (b : Bool) (x y : Program _ ℕ _ NB) => (constant _ BB b).fanout (x.fanout y)
  ifProgram flag o
    (ifProgram (isNatProgram t 0) (mk false (addP m a) (natProgram 0))
      (ifProgram (ltP m a) (mk false m (natProgram 0))
        (ifProgram (ltP m (addP a n)) (mk true c (subP m a)) (mk false (subP m n) (natProgram 0)))))

theorem legOStepP_run (o : Bool × ℕ × ℕ) (d : ℕ × ℕ × ℕ × ℕ) : legOStepP.run (o, d) = legOStepN o d := by
  obtain ⟨b, m, i⟩ := o
  obtain ⟨t, a, n, c⟩ := d
  simp only [legOStepP, legOStepN, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, isNatProgram_run, ltP_run, addP_run, subP_run, natProgram_run, constant_run]
  by_cases hb : b = true
  · simp [hb]
  · have hb' : b = false := by simpa using hb
    subst hb'
    by_cases ht : t = 0 <;> simp [ht] <;> split_ifs <;> simp_all

theorem legNB_size_sub (m k : ℕ) : natBitEncoding.size (m - k) ≤ natBitEncoding.size m :=
  natBitEncoding_size_mono (Nat.sub_le m k)

theorem legOStep_size (o : Bool × ℕ × ℕ) (d : ℕ × ℕ × ℕ × ℕ) :
    legOB.size (legOStepN o d) ≤ legOB.size o + 2 * legDB.size d + 4 := by
  obtain ⟨b, m, i⟩ := o
  obtain ⟨t, a, n, c⟩ := d
  have hadd := natBitEncoding_size_add_le m a
  have hs1 := legNB_size_sub m a
  have hs2 := legNB_size_sub m n
  have hb : ∀ x : Bool, BB.size x = 1 := fun x => by cases x <;> rfl
  simp only [legOStepN, legOB, legDB, prodBitEncoding_size, hb, legNbs] at *
  split_ifs <;> simp only [prodBitEncoding_size, hb, legNbs] <;> simp [natBitEncoding_size_eq_natSize] at * <;> omega

/-- **The origin of an index** through index maps read from the innermost, as a program. -/
def legOFoldP : Program ((Bool × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) (Bool × ℕ × ℕ)
    (prodBitEncoding legOB (listBitEncoding legDB)) legOB :=
  linFold legOB legDB legOStepP 2 4 (by
    intro s x
    rw [legOStepP_run]
    exact legOStep_size s x)

theorem legOFoldP_run (o : Bool × ℕ × ℕ) (ds : List (ℕ × ℕ × ℕ × ℕ)) :
    legOFoldP.run (o, ds) = ds.foldl legOStepN o := by
  simp only [legOFoldP, linFold_run, legOStepP_run]

variable {I : Type} {eI : BitEncoding I}

/-- The length of a spelled symbolic string, as a program. -/
def legWLenP (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (wP : Program I (List SItem) eI swBits) :
    Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram wP (getDP ((projectFirst NB BB).comp (entProgram sitemBits))
    (inProgram lensP) 0))

theorem legWLenP_run (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (wP : Program I (List SItem) eI swBits)
    (x : I) : (legWLenP lensP wP).run x = legWLen (lensP.run x) (wP.run x) := by
  simp only [legWLenP, Program.comp_run, naturalListSum_run, mapWithProgram_run, getDP_run, projectFirst_run,
    entProgram_run, inProgram_run, legWLen]

variable (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (capLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)

/-- **An index map read off the tokens as numbers**, as a program on the map and the input. -/
def legConvP : Program (LegRawD × I) (ℕ × ℕ × ℕ × ℕ) (prodBitEncoding legRawB eI) legDB :=
  let r := projectFirst legRawB eI
  let x := projectSecond legRawB eI
  let t := (projectFirst NB _).comp r
  let w := (projectFirst swBits NB).comp ((projectSecond NB _).comp r)
  let f := (projectSecond swBits NB).comp ((projectSecond NB _).comp r)
  let len := legWLenP (lensP.comp x) w
  ifProgram (isNatProgram t 0) ((natProgram 0).fanout (len.fanout ((natProgram 0).fanout (natProgram 0))))
    (ifProgram (isNatProgram t 1) ((natProgram 0).fanout (f.fanout ((natProgram 0).fanout (natProgram 0))))
      ((natProgram 1).fanout (len.fanout ((capLenP.comp (x.fanout f)).fanout f))))

theorem legConvP_run (r : LegRawD) (x : I) :
    (legConvP lensP capLenP).run (r, x) =
      legEncD (legConv (lensP.run x) (fun c => capLenP.run (x, c)) r) := by
  obtain ⟨t, w, f⟩ := r
  simp only [legConvP, ifProgram_run, SymPlGH.Paper.Section14Composite.ecTag_true, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, natProgram_run, legWLenP_run, legConv]
  split_ifs <;> rfl

variable {P : PlusData} (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (pathP : Program I (List Step) eI stepsBits)
  (mP : Program I ℕ eI NB) (capVP : Program ((I × ℕ) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI NB) NB) NB)

/-- **The coordinate of the front at an index**, as a program: the walk of the position, the index maps as numbers,
the origin of the index read from the innermost map, and the coordinate at the origin. -/
def legFvP : Program I ℕ eI NB :=
  let pds := (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond (dtoksBits P) _).comp
    (legWalkP toksP pathP)))
  let ds := mapWithProgram pds (legConvP lensP capLenP)
  let o := legOFoldP.comp (((constant _ BB false).fanout (mP.fanout (natProgram 0))).fanout (revProgram ds))
  let flag := (projectFirst BB _).comp o
  let c := (projectFirst NB NB).comp ((projectSecond BB _).comp o)
  let i := (projectSecond NB NB).comp ((projectSecond BB _).comp o)
  ifProgram flag (capVP.comp ((Program.identity eI |>.fanout c).fanout i)) (natProgram 0)

theorem legResolve_enc (cv : ℕ → ℕ → ℕ) (o : LegOrigin) :
    legResolve (fun _ => 0) cv o = if (legEncO o).1 then cv (legEncO o).2.1 (legEncO o).2.2 else 0 := by
  rcases o with m | ⟨c, i⟩ <;> rfl

/-- **The program prints the coordinate at the origin of the index** through the index maps read by the walk. -/
theorem legFvP_run (x : I) :
    (legFvP lensP capLenP toksP pathP mP capVP).run x =
      legResolve (fun _ => 0) (fun c i => capVP.run ((x, c), i))
        (legOriginOf (((legWalk (pathP.run x) (legNorm (toksP.run x), 0, 0, [])).2.2.2).map
          (legConv (lensP.run x) fun c => capLenP.run (x, c))) (mP.run x)) := by
  rw [legResolve_enc, legEncO_originOf]
  simp only [legFvP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    legOFoldP_run, constant_run, natProgram_run, revProgram_run, mapWithProgram_run, legWalkP_run, legConvP_run,
    Program.identity_run, List.map_map]
  rfl

/-- **The program prints the coordinate of the front of a disc of the pruned family at an index** (`frontVarsAt`):
at an input whose programs give the tokens of a symbolic disc spelling the outermost disc (with an empty front and fitting
readers of the pairings), the position of the disc, the lengths of the words of the program and the index, where the
programs of the readers of the pairings give, at the level of every pairing of the family before the position, the
number of its readers and their coordinates. -/
theorem legFvP_eq {Cat : PlusCatalogue P} {ws : WordProgram} (leaf : Disc Letter (Section14Composite.Piece P) → Bool)
    (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ) (x : I)
    {sΔ : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)} (hr : DRel Cat ws sΔ Δ)
    (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0) {δ : Disc Letter (Section14Composite.Piece P)}
    {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) (ht : toksP.run x = Disc.stoks Cat ws sΔ)
    (hp : pathP.run x = p) (hl : lensP.run x = SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws))
    (hml : mP.run x < (frontVarsAt leaf capV Δ p).length)
    (hcap : ∀ q δ', (δ', q) ∈ Δ.family → q <+: p → capLenP.run (x, q.length) = (capV q δ').length ∧
      ∀ i < (capV q δ').length, capVP.run ((x, q.length), i) = (capV q δ').getD i 0) :
    (legFvP lensP capLenP toksP pathP mP capVP).run x = (frontVarsAt leaf capV Δ p).getD (mP.run x) 0 := by
  rw [legFvP_run, frontVarsAt_legOrigin Cat ws leaf capV sΔ Δ hr hc hf hm (fun c => capLenP.run (x, c))
    (fun c i => capVP.run ((x, c), i)) hcap _ hml, ht, hp, hl]

end SymPlGH.Paper.Section14Record
