module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRibbons

/-!
# The value of a band as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The length of the input of a leaf is read off its tokens and the lengths of the words (`lenOfToksL`); the leaves of a
region with their lengths and products are one pass over the leaves, and the leaf holding a letter one more pass
(`cumStep`, `foldl_cumStep`). So the value of a band (`bandValC`) is a program on the leaves with their regions, the
number of composites and the lengths of the words (`bandValP`, `bandValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run leP leP_run ltP ltP_run subP subP_run
  addP addP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run flatMapWithProgram
  flatMapWithProgram_run lengthProgram lengthProgram_run wordLens)

section Lens

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- The default token, of no node. -/
abbrev noTokV : CToken := (10, 0, (0, false), (0, false))

/-- **The length of the input of a leaf**, from its tokens and the lengths of the words. -/
def lenOfToksL (lens : List ℕ) (ts : List CToken) : ℕ :=
  let t := ts.headD noTokV
  if t.1 = 0 then (List.ofFn fun k : Fin R₀.signature.coupons => (R₀.signature.input k).length).getD t.2.1 0
  else if t.1 = 1 then 1
  else if t.1 = 2 then lens.getD t.2.2.1.1 0
  else if t.1 = 3 then lens.getD t.2.2.1.1 0
  else if t.1 = 5 then lens.getD t.2.2.1.1 0 + lens.getD t.2.2.1.1 0
  else if t.1 = 6 then ts.length - 1
  else 0

theorem lenPortV (ws : WordProgram) (q : ℕ × Bool) : (portWordAt ws q).length = (wordLens ws).getD q.1 0 := by
  rw [← SymPlGH.Record.Direct.CoreProg.word_length]
  unfold portWordAt
  split <;> simp [length_dualWord]

theorem lenOfToksL_eq (ws : WordProgram) (ts : List CToken) :
    lenOfToksL (R₀ := R₀) (wordLens ws) ts = lenOfToks (R₀ := R₀) ws ts := by
  unfold lenOfToksL lenOfToks
  match ts with
  | [] => simp
  | (t1, a, s, u) :: rest =>
      simp only [List.headD_cons, List.length_cons, Nat.add_sub_cancel, lenPortV]
      rcases t1 with _ | _ | _ | _ | _ | _ | _ | t1
      · by_cases h : a < R₀.signature.coupons <;> simp [getD_ofFn_eq, h]
      all_goals simp

end Lens

section Band

variable {V : Type} [Group V] [Fintype V]

/-- **One step of the search of the entry holding a place**: the place left, and the entry once found. -/
def cumStep (s : ℕ × Option V) (e : ℕ × V) : ℕ × Option V :=
  match s.2 with
  | some _ => s
  | none => if s.1 < e.1 then (s.1, some e.2) else (s.1 - e.1, none)

theorem foldl_cumStep_found : ∀ (l : List (ℕ × V)) (k : ℕ) (v : V), l.foldl cumStep (k, some v) = (k, some v)
  | [], _, _ => rfl
  | _ :: l, k, v => by rw [List.foldl_cons]; exact foldl_cumStep_found l k v

theorem foldl_cumStep : ∀ (l : List (ℕ × V)) (k : ℕ), (l.foldl cumStep (k, none)).2 = cumLookup l k
  | [], _ => rfl
  | (len, a) :: l, k => by
      rw [List.foldl_cons, cumLookup]
      simp only [cumStep]
      split_ifs with h
      · rw [foldl_cumStep_found]
      · exact foldl_cumStep l (k - len)

end Band

section BandP

variable {H : Type} [Group H] [Fintype H] {V : Type} [Group V] [Fintype V]

local notation "LB" => leB H V

/-- The encoding of the state of the search. -/
abbrev cumB (V : Type) [Fintype V] : BitEncoding (ℕ × Option V) := prodBitEncoding NB (optionBitEncoding (valB V))

/-- The encoding of an entry with its length. -/
abbrev lvB (V : Type) [Fintype V] : BitEncoding (ℕ × V) := prodBitEncoding NB (valB V)

/-- **One step of the search**, as a program. -/
def cumStepP : Program ((ℕ × Option V) × (ℕ × V)) (ℕ × Option V) (prodBitEncoding (cumB V) (lvB V)) (cumB V) :=
  let s : Program _ (ℕ × Option V) _ (cumB V) := projectFirst _ _
  let e : Program _ (ℕ × V) _ (lvB V) := projectSecond _ _
  let k : Program _ ℕ _ NB := (projectFirst _ _).comp s
  let o : Program _ (Option V) _ (optionBitEncoding (valB V)) := (projectSecond _ _).comp s
  let l : Program _ ℕ _ NB := (projectFirst _ _).comp e
  let a : Program _ V _ (valB V) := (projectSecond _ _).comp e
  ifProgram ((optionIsSome _).comp o) s
    (ifProgram (ltP k l) (k.fanout ((optionSome _).comp a)) ((subP k l).fanout (constant _ _ none)))

theorem cumStepP_run (s : ℕ × Option V) (e : ℕ × V) : (cumStepP (V := V)).run (s, e) = cumStep s e := by
  obtain ⟨k, o⟩ := s
  cases o
  · by_cases h : k < e.1 <;> simp [cumStepP, cumStep, optionIsSome_run, optionSome_run, constant_run, h]
  · simp [cumStepP, cumStep, optionIsSome_run]

theorem cumStepP_size (s : ℕ × Option V) (e : ℕ × V) :
    (cumB V).size ((cumStepP (V := V)).run (s, e)) ≤
      (cumB V).size s + 0 * (lvB V).size e + (2 * finBitEncodingUniformBound (Fintype.card V) + 2) := by
  rw [cumStepP_run]
  obtain ⟨k, o⟩ := s
  obtain ⟨len, a⟩ := e
  have hv := finTypeBits_size_le V a
  have hk : natBitEncoding.size (k - len) ≤ natBitEncoding.size k := by
    rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]; exact Nat.size_le_size (by omega)
  cases o with
  | some v => simp [cumStep]
  | none =>
      simp only [cumStep]
      split_ifs
      · simp only [cumB, valB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
          NB_size_eq] at hv ⊢
        omega
      · simp only [cumB, prodBitEncoding_size, optionBitEncoding_size_none, NB_size_eq] at hk ⊢
        omega

/-- **The entry holding a place**, as a program. -/
def cumLookupP {I : Type} {eI : BitEncoding I} (l : Program I (List (ℕ × V)) eI (listBitEncoding (lvB V)))
    (k : Program I ℕ eI NB) : Program I (Option V) eI (optionBitEncoding (valB V)) :=
  (projectSecond _ _).comp ((linFold (cumB V) (lvB V) cumStepP 0 _ cumStepP_size).comp
    ((k.fanout (constant _ _ none)).fanout l))

theorem cumLookupP_run {I : Type} {eI : BitEncoding I} (l : Program I (List (ℕ × V)) eI (listBitEncoding (lvB V)))
    (k : Program I ℕ eI NB) (i : I) : (cumLookupP l k).run i = cumLookup (l.run i) (k.run i) := by
  simp only [cumLookupP, Program.comp_run, Program.fanout_run, linFold_run, constant_run, projectSecond_run,
    cumStepP_run]
  exact foldl_cumStep _ _

/-- The context of the value of a band: the leaves with their regions, those on the text tuple after the variables,
the number of composites and the lengths of the words. -/
abbrev BCtx (H V : Type) := (List (LeafE H V) × List (LeafE H V)) × (ℕ × List ℕ)

/-- The encoding of the context of the value of a band. -/
abbrev bctxB (H V : Type) [Fintype H] [Fintype V] : BitEncoding (BCtx H V) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding (leB H V)) (listBitEncoding (leB H V)))
    (prodBitEncoding NB (listBitEncoding NB))

end BandP

section BandP2

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] {V : Type} [Group V]
  [Fintype V]

/-- The code of a region: `0` for the whole expression, `i + 1` for the composite `i`. -/
def bandCode : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

theorem bandCode_inj {a b : Option ℕ} : bandCode a = bandCode b ↔ a = b := by
  cases a <;> cases b <;> simp [bandCode]

/-- The leaf of the region `b` with its length and product, from the lengths of the words. -/
def selRegionL (lens : List ℕ) (b : Option ℕ) (le : LeafE H V) : Option (ℕ × V) :=
  if le.2.2.1 = b then some (lenOfToksL (R₀ := R₀) lens le.2.2.2.2, le.2.2.2.1) else none

theorem selRegionL_eq {RT : RecordDatum L} {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (ws : WordProgram)
    (b : Option ℕ) (le : LeafE H (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :
    selRegionL (R₀ := R₀) (wordLens ws) b le = selRegion hτ ws b le := by
  unfold selRegionL selRegion
  rw [lenOfToksL_eq]

/-- Equality of two numbers, as a program. -/
def eqNatV {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) : Program I Bool eI BB := equal.comp (x.fanout y)

@[simp] theorem eqNatV_run {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) (i : I) :
    (eqNatV x y).run i = decide (x.run i = y.run i) := by
  simp [eqNatV]

/-- **The length of the input of a leaf**, as a program on its tokens and the lengths of the words. -/
def lenOfToksP {I : Type} {eI : BitEncoding I} (ts : Program I (List CToken) eI TB) (lens : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I ℕ eI NB :=
  let t : Program I CToken eI ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program I ℕ eI NB := (projectFirst _ _).comp t
  let a : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let q : Program I ℕ eI NB :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let lq : Program I ℕ eI NB := getDP q lens 0
  ifProgram (isNatProgram tag 0) (getDP a (constant _ (listBitEncoding NB)
      (List.ofFn fun k : Fin R₀.signature.coupons => (R₀.signature.input k).length)) 0)
    (ifProgram (isNatProgram tag 1) (natProgram 1) (ifProgram (isNatProgram tag 2) lq (ifProgram (isNatProgram tag 3) lq (ifProgram (isNatProgram tag 5) (addP lq lq)
      (ifProgram (isNatProgram tag 6) (subP (lengthProgram ts) (natProgram 1)) (natProgram 0))))))

theorem lenOfToksP_run {I : Type} {eI : BitEncoding I} (ts : Program I (List CToken) eI TB)
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (lenOfToksP (R₀ := R₀) ts lens).run i = lenOfToksL (R₀ := R₀) (lens.run i) (ts.run i) := by
  simp only [lenOfToksP, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
    constant_run, natProgram_run, addP_run, subP_run, lengthProgram_run, lenOfToksL]
  rw [List.headD_eq_getD]
  by_cases h0 : ((ts.run i).getD 0 noTokV).1 = 0
  · simp [h0]
  · by_cases h1 : ((ts.run i).getD 0 noTokV).1 = 1
    · simp [h1]
    · by_cases h2 : ((ts.run i).getD 0 noTokV).1 = 2
      · simp [h2]
      · by_cases h3 : ((ts.run i).getD 0 noTokV).1 = 3
        · simp [h3]
        · by_cases h5 : ((ts.run i).getD 0 noTokV).1 = 5
          · simp [h5]
          · by_cases h6 : ((ts.run i).getD 0 noTokV).1 = 6
            · simp [h6]
            · simp [h0, h1, h2, h3, h5, h6]

/-- **The leaves of a region with their lengths and products**, as a program. -/
def regionLeavesP {I : Type} {eI : BitEncoding I} (b : Program I ℕ eI NB) (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V)))
    (lens : Program I (List ℕ) eI (listBitEncoding NB)) : Program I (List (ℕ × V)) eI (listBitEncoding (lvB V)) :=
  let le : Program (LeafE H V × I) (LeafE H V) _ (leB H V) := entProgram _
  let band : Program (LeafE H V × I) (Option ℕ) _ (optionBitEncoding NB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le))
  let code : Program (LeafE H V × I) ℕ _ NB :=
    EvenProg.optCaseE band (addP (projectFirst NB _) (natProgram 1)) (natProgram 0)
  let toks : Program (LeafE H V × I) (List CToken) _ TB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  let acc : Program (LeafE H V × I) V _ (valB V) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))
  flatMapWithProgram lv (ifProgram (eqNatV code (inProgram b)) (singleProgram ((lenOfToksP (R₀ := R₀) toks (inProgram lens)).fanout acc))
    (constant _ _ []))

theorem regionLeavesP_run {I : Type} {eI : BitEncoding I} (b : Program I ℕ eI NB)
    (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V))) (lens : Program I (List ℕ) eI (listBitEncoding NB))
    (bb : Option ℕ) (i : I) (hb : b.run i = bandCode bb) :
    (regionLeavesP (R₀ := R₀) b lv lens).run i = (lv.run i).filterMap (selRegionL (R₀ := R₀) (lens.run i) bb) := by
  simp only [regionLeavesP, flatMapWithProgram_run, ifProgram_run, eqNatV_run, inProgram_run, singleProgram_run, constant_run, Program.fanout_run,
    Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, hb, lenOfToksP_run, EvenProg.optCaseE_run]
  rw [List.filterMap_eq_flatMap_toList]
  congr 1
  funext le
  obtain ⟨o, ρ, band, acc, ts⟩ := le
  unfold selRegionL
  cases band <;> cases bb <;> simp [bandCode] <;> split_ifs <;> rfl

/-- **The value of a band**, as a program on the composite, the letter and the context. -/
def bandValP : Program ((ℕ × ℕ) × BCtx H V) V (prodBitEncoding (prodBitEncoding NB NB) (bctxB H V)) (valB V) :=
  let i : Program _ ℕ _ NB := (projectFirst _ _).comp (projectFirst _ _)
  let k : Program _ ℕ _ NB := (projectSecond _ _).comp (projectFirst _ _)
  let cx : Program _ (BCtx H V) _ (bctxB H V) := projectSecond _ _
  let lv : Program _ (List (LeafE H V)) _ (listBitEncoding (leB H V)) := (projectFirst _ _).comp ((projectFirst _ _).comp cx)
  let lv₀ : Program _ (List (LeafE H V)) _ (listBitEncoding (leB H V)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp cx)
  let nc : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp cx)
  let lens : Program _ (List ℕ) _ (listBitEncoding NB) := (projectSecond _ _).comp ((projectSecond _ _).comp cx)
  let getD1 : Program (Option V) V (optionBitEncoding (valB V)) (valB V) := ofFiniteDomain _ _ fun o => o.getD 1
  ifProgram (ltP i nc) (getD1.comp (cumLookupP (regionLeavesP (R₀ := R₀) (addP i (natProgram 1)) lv lens) k))
    (getD1.comp (cumLookupP (regionLeavesP (R₀ := R₀) (natProgram 0) lv₀ lens) k))

theorem bandValP_run (i k : ℕ) (cx : BCtx H V) :
    (bandValP (R₀ := R₀)).run ((i, k), cx) =
      if i < cx.2.1 then (cumLookup (cx.1.1.filterMap (selRegionL (R₀ := R₀) cx.2.2 (some i))) k).getD 1
      else (cumLookup (cx.1.2.filterMap (selRegionL (R₀ := R₀) cx.2.2 none)) k).getD 1 := by
  simp only [bandValP, ifProgram_run, ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, cumLookupP_run]
  rw [regionLeavesP_run (R₀ := R₀) _ _ _ (some i) _ (by simp [bandCode]),
    regionLeavesP_run (R₀ := R₀) _ _ _ none _ (by simp [bandCode])]
  by_cases h : i < cx.2.1 <;> simp [h]

end BandP2

end SymPlGH.Paper.Section14Record
