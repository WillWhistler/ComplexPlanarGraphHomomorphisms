module

public import SymPlGH.Even.Direct.RunStepProgram
public import SymPlGH.Algorithm.Bands.RunShape
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The records of the reduction by run steps as a program

Lemma 14.34 (the binary lengths of the interval calculation: all recorded operations, the partial turns
included, are polynomially many). A run step on a well-formed system never makes its encoding longer
(`sysSize_le_of_shape`, from `rstep_shape`), and every record it writes is bounded by the size of the system and the
number of bands (`rstep_recs`). The records of the reduction are a capped threaded fold of the run step over
`5 (n + 1)³` ticks, `n` the size of the system (`runRecordsProgram`): the ticks suffice (`rFuel_le_size`), and on a
well-formed system every state stays below the cap, so the run is the records of the reduction
(`runRecordsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

/-! ## Sizes of lists -/

/-- The bit size of a list is twice the sum of the sizes of its entries plus their framing bits. -/
theorem listBitEncoding_size_eq_sum {α : Type} (enc : BitEncoding α) (l : List α) :
    (listBitEncoding enc).size l = 2 * ((l.map fun x => enc.size x + 1).sum + 1) := by
  rw [listBitEncoding_size]
  congr 1
  induction l with
  | nil => rfl
  | cons x l ih => simp [listEncodingTokenCount, ih]; omega

/-- The bit size of a list is invariant under permutations. -/
theorem listBitEncoding_size_perm {α : Type} (enc : BitEncoding α) {l l' : List α} (h : l.Perm l') :
    (listBitEncoding enc).size l = (listBitEncoding enc).size l' := by
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum, (h.map _).sum_eq]

/-- The bit size of a sublist up to permutation is at most that of the list. -/
theorem listBitEncoding_size_subperm {α : Type} (enc : BitEncoding α) {l l' : List α} (h : l.Subperm l') :
    (listBitEncoding enc).size l ≤ (listBitEncoding enc).size l' := by
  obtain ⟨m, hm, hs⟩ := h
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum, ← (hm.map _).sum_eq]
  have := (hs.map (fun x => enc.size x + 1)).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

/-- Pointwise smaller entries give a smaller list. -/
theorem listBitEncoding_size_forall₂ {α : Type} (enc : BitEncoding α) {l l' : List α}
    (h : List.Forall₂ (fun x y => enc.size x ≤ enc.size y) l l') :
    (listBitEncoding enc).size l ≤ (listBitEncoding enc).size l' := by
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum]
  have : (l.map fun x => enc.size x + 1).sum ≤ (l'.map fun x => enc.size x + 1).sum := by
    induction h with
    | nil => exact le_rfl
    | cons hxy _ ih => simp only [List.map_cons, List.sum_cons]; omega
  omega

/-! ## A run step never makes the system longer -/

/-- The bit size of a band is twice the size of its first component, plus 5. -/
theorem bandB_size (b : Band Bool) : bandB.size b = 2 * natBitEncoding.size b.1 + 5 := by
  simp only [prodBitEncoding_size, boolBitEncoding_size]

/-- The bit size of a band system is the sum of the sizes of its components with framing bits. -/
theorem sysB_size (S : System Bool) :
    sysB.size S = 2 * (listBitEncoding bandB).size S.bands + 1 + (2 * LNB.size S.src + 1 + LNB.size S.img) := by
  simp only [prodBitEncoding_size]

/-- **A step of the shape of a run step between well-formed systems does not make the encoding longer.** -/
theorem sysSize_le_of_shape {S S' : System Bool} (hS : S.WF) (hS' : S'.WF) (h : StepShape S S') :
    sysB.size S' ≤ sysB.size S := by
  rw [sysB_size, sysB_size]
  have hb : (listBitEncoding bandB).size S'.bands ≤ (listBitEncoding bandB).size S.bands := by
    refine listBitEncoding_size_forall₂ bandB (List.forall₂_iff_get.mpr ⟨h.len_eq, fun i h1 h2 => ?_⟩)
    rw [bandB_size, bandB_size]
    have hl := h.lenOf_le i
    rw [lenOf_eq_getD, lenOf_eq_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hl
    simp only [Option.getD_some] at hl
    have := natBitEncoding_size_mono hl
    simp only [List.get_eq_getElem]
    omega
  have hs : LNB.size S'.src ≤ LNB.size S.src := listBitEncoding_size_subperm NB h.sub
  have hi : LNB.size S'.img = LNB.size S'.src := listBitEncoding_size_perm NB hS'.perm
  have hi' : LNB.size S.img = LNB.size S.src := listBitEncoding_size_perm NB hS.perm
  omega

/-! ## The bounds of the records -/

/-- The bit size is monotone. -/
theorem nsz_le_of_le' {a b : ℕ} (h : a ≤ b) : natBitEncoding.size a ≤ natBitEncoding.size b :=
  natBitEncoding_size_mono h

/-- **A record with numbers at most `M` and at most `r` slices has at most `(r + 1)(8 s + 30)` bits**, `s` the bit
length of `M`. -/
theorem mrecBits_size_le {M r : ℕ} {x : MRecord} (hx : x.Bounded M r) :
    mrecBits.size x ≤ (r + 1) * (8 * natBitEncoding.size M + 30) := by
  have h2 : natBitEncoding.size 2 ≤ 2 := size_le_of_lt_two_pow (by norm_num)
  have h1 : natBitEncoding.size 1 ≤ 2 := size_le_of_lt_two_pow (by norm_num)
  have h0 : natBitEncoding.size 0 = 0 := rfl
  rw [mrecBits_size]
  cases x with
  | iso w ρ m =>
      have := nsz_le_of_le' (show w ≤ M from hx)
      simp only [mrecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      have hnil : (listBitEncoding SlB).size [] = 2 := rfl
      nlinarith
  | move l s ρ =>
      have := nsz_le_of_le' hx.1
      have := nsz_le_of_le' hx.2
      simp only [mrecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      have hnil : (listBitEncoding SlB).size [] = 2 := rfl
      nlinarith
  | batch k sl =>
      have hk := nsz_le_of_le' hx.1
      have hsl : (listBitEncoding SlB).size sl ≤ 2 * (sl.length * (4 * natBitEncoding.size M + 3 + 1) + 1) :=
        listBitEncoding_size_le _ _ _ fun y hy => by
          have := nsz_le_of_le' (hx.2.2 y hy).1
          have := nsz_le_of_le' (hx.2.2 y hy).2
          simp only [prodBitEncoding_size, boolBitEncoding_size, NB]
          omega
      have hlen : sl.length * (4 * natBitEncoding.size M + 3 + 1) ≤ r * (4 * natBitEncoding.size M + 4) :=
        Nat.mul_le_mul hx.2.1 (by omega)
      simp only [mrecCode, prodBitEncoding_size, boolBitEncoding_size, NB]
      nlinarith

/-! ## The size of a system bounds its lengths -/

/-- Every band length is below two to the size of the system. -/
theorem lenOf_lt_two_pow (S : System Bool) (i : ℕ) : S.lenOf i < 2 ^ sysB.size S := by
  rw [lenOf_eq_getD]
  by_cases hi : i < S.bands.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have h1 : bandB.size S.bands[i] ≤ (listBitEncoding bandB).size S.bands :=
      elementSize_le_listBitEncodingSize bandB (List.getElem_mem hi)
    have h2 := bandB_size S.bands[i]
    have h3 := sysB_size S
    exact lt_two_pow_of_size (by omega)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.two_pow_pos _

/-- There are at most as many source bands as the size of the system. -/
theorem src_length_le (S : System Bool) : S.src.length ≤ sysB.size S := by
  have h1 : S.src.length ≤ LNB.size S.src := length_le_listBitEncodingSize NB _
  have h2 := sysB_size S
  omega

/-- **The size of a system has at most `2 n + 1` bits** for a system of `n` bits. -/
theorem size_size_le (S : System Bool) : natBitEncoding.size (S.size + 1) ≤ 2 * sysB.size S + 1 := by
  apply size_le_of_lt_two_pow
  have hsum : S.size ≤ S.src.length * 2 ^ sysB.size S := by
    unfold System.size
    have := List.sum_le_length_nsmul (S.src.map S.lenOf) (2 ^ sysB.size S) (fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact (lenOf_lt_two_pow S i).le)
    simpa using this
  have hr := src_length_le S
  have hp : sysB.size S + 1 ≤ 2 ^ sysB.size S := Nat.lt_two_pow_self
  have hm : S.src.length * 2 ^ sysB.size S ≤ sysB.size S * 2 ^ sysB.size S := Nat.mul_le_mul_right _ hr
  have hm2 : (sysB.size S + 1) * 2 ^ sysB.size S ≤ 2 ^ sysB.size S * 2 ^ sysB.size S := Nat.mul_le_mul_right _ hp
  have he : 2 ^ (2 * sysB.size S + 1) = 2 * (2 ^ sysB.size S * 2 ^ sysB.size S) := by ring
  rw [he, Nat.add_mul, Nat.one_mul] at *
  have := Nat.two_pow_pos (sysB.size S)
  omega

/-- A cubic bound on the fuel. -/
theorem fuel_poly (n : ℕ) : (n + 1) * ((2 * n + 1) * (2 * n + 1) + 2) ≤ 5 * (n + 1) ^ 3 := by nlinarith

/-- **The fuel of the reduction is at most `5 (n + 1)³`** for a system of `n` bits. -/
theorem rFuel_le_size (S : System Bool) : rFuel (S.size + 1) S.src.length ≤ 5 * (sysB.size S + 1) ^ 3 := by
  have h1 := rFuel_le S.size S.src.length
  have h2 := size_size_le S
  have h3 := src_length_le S
  rw [natBitEncoding_size_eq_natSize] at h2
  have h4 : (S.src.length + 1) * ((2 * S.src.length + 1) * Nat.size (S.size + 1) + 2) ≤
      (sysB.size S + 1) * ((2 * sysB.size S + 1) * (2 * sysB.size S + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul (show 2 * S.src.length + 1 ≤ 2 * sysB.size S + 1 by omega) h2
                                  omega)
  have := fuel_poly (sysB.size S)
  omega

/-! ## The fold of run steps -/

/-- The invariant of the fold of run steps from a system of `n0` bits, size `M0` and `r0` bands. -/
def FoldInv (n0 M0 r0 : ℕ) (st : System Bool × List MRecord) : Prop :=
  st.1.WF ∧ sysB.size st.1 ≤ n0 ∧ st.1.size ≤ M0 ∧ st.1.src.length ≤ r0 ∧ ∀ x ∈ st.2, x.Bounded M0 r0

/-- Folding the run step keeps the fold invariant. -/
theorem foldl_rstepT_inv (n0 M0 r0 : ℕ) : ∀ (fuel : List Unit) (st : System Bool × List MRecord),
    FoldInv n0 M0 r0 st → FoldInv n0 M0 r0 (fuel.foldl (fun s _ => rstepT s) st) ∧
      (fuel.foldl (fun s _ => rstepT s) st).2.length ≤ st.2.length + fuel.length * (r0 + 1)
  | [], st, h => ⟨h, by simp⟩
  | u :: fuel, st, h => by
      rw [List.foldl_cons]
      obtain ⟨hW, hn, hM, hr, hb⟩ := h
      have step : FoldInv n0 M0 r0 (rstepT st) ∧ (rstepT st).2.length ≤ st.2.length + (r0 + 1) := by
        cases hst : rstep st.1 with
        | none =>
            have e : rstepT st = st := by unfold rstepT; rw [hst]
            rw [e]
            exact ⟨⟨hW, hn, hM, hr, hb⟩, by omega⟩
        | some y =>
            obtain ⟨S', R⟩ := y
            have e : rstepT st = (S', R ++ st.2) := by unfold rstepT; rw [hst]
            rw [e]
            have hW' := rstep_wf hW hst
            obtain ⟨hR1, hR2⟩ := rstep_recs hW hst
            obtain ⟨hs1, hs2⟩ := rstep_shrinks hW hst
            have hsz := sysSize_le_of_shape hW hW' (rstep_shape hW hst)
            refine ⟨⟨hW', by simp only; omega, by simp only; omega, by simp only; omega, fun x hx => ?_⟩, ?_⟩
            · rcases List.mem_append.mp hx with hx | hx
              · exact (hR2 x hx).mono hM hr
              · exact hb x hx
            · simp only [List.length_append]
              omega
      obtain ⟨g1, g2⟩ := foldl_rstepT_inv n0 M0 r0 fuel (rstepT st) step.1
      refine ⟨g1, ?_⟩
      simp only [List.length_cons]
      have := step.2
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Folding the run step program is folding the run step. -/
theorem foldl_rstepS (fuel : List Unit) (st : System Bool × List MRecord) :
    fuel.foldl (fun s e => rstepS (s, e)) st = fuel.foldl (fun s _ => rstepT s) st := rfl

/-- A polynomial bound used for the reduction records. -/
theorem rrec_poly (n : ℕ) :
    2 * n + 1 + 2 * (5 * (n + 1) ^ 3 * (n + 1) * ((n + 1) * (8 * (2 * n + 1) + 30) + 1) + 1) ≤ 400 * (n + 1) ^ 6 := by
  have h1 : (n + 1) * (8 * (2 * n + 1) + 30) + 1 ≤ 39 * (n + 1) ^ 2 := by nlinarith
  have h2 : 5 * (n + 1) ^ 3 * (n + 1) * ((n + 1) * (8 * (2 * n + 1) + 30) + 1) ≤
      5 * (n + 1) ^ 3 * (n + 1) * (39 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
  have h3 : 5 * (n + 1) ^ 3 * (n + 1) * (39 * (n + 1) ^ 2) = 195 * (n + 1) ^ 6 := by ring
  have h4 : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  omega

/-- **The states of the fold of run steps from a well-formed system stay below the cap.** -/
theorem rstep_prefixBound {S : System Bool} (hS : S.WF) (consumed remaining : List Unit)
    (hsplit : List.replicate (5 * (sysB.size S + 1) ^ 3) () = consumed ++ remaining) :
    RedB.size (consumed.foldl (fun s _ => rstepT s) (S, [])) ≤ 400 * (sysB.size S + 1) ^ 6 := by
  have hinv : FoldInv (sysB.size S) S.size S.src.length (S, []) :=
    ⟨hS, le_rfl, le_rfl, le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
  obtain ⟨⟨-, hn, -, -, hb⟩, hl⟩ := foldl_rstepT_inv _ _ _ consumed (S, []) hinv
  generalize consumed.foldl (fun s _ => rstepT s) (S, []) = fin at hn hb hl ⊢
  have hc : consumed.length ≤ 5 * (sysB.size S + 1) ^ 3 := by
    have := congrArg List.length hsplit
    simp only [List.length_replicate, List.length_append] at this
    omega
  have hr := src_length_le S
  have hM : natBitEncoding.size S.size ≤ 2 * sysB.size S + 1 :=
    (natBitEncoding_size_mono (Nat.le_succ _)).trans (size_size_le S)
  have hK : ∀ x ∈ fin.2, mrecBits.size x ≤ (sysB.size S + 1) * (8 * (2 * sysB.size S + 1) + 30) := by
    intro x hx
    have := mrecBits_size_le (hb x hx)
    have : (S.src.length + 1) * (8 * natBitEncoding.size S.size + 30) ≤
        (sysB.size S + 1) * (8 * (2 * sysB.size S + 1) + 30) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hacc := listBitEncoding_size_le _ _ _ hK
  have hlen : fin.2.length ≤ 5 * (sysB.size S + 1) ^ 3 * (sysB.size S + 1) := by
    simp only [List.length_nil, Nat.zero_add] at hl
    exact hl.trans (Nat.mul_le_mul hc (by omega))
  have hsz : RedB.size fin = 2 * sysB.size fin.1 + 1 + (listBitEncoding mrecBits).size fin.2 :=
    prodBitEncoding_size _ _ _
  have hmul : fin.2.length * ((sysB.size S + 1) * (8 * (2 * sysB.size S + 1) + 30) + 1) ≤
      5 * (sysB.size S + 1) ^ 3 * (sysB.size S + 1) * ((sysB.size S + 1) * (8 * (2 * sysB.size S + 1) + 30) + 1) :=
    Nat.mul_le_mul_right _ hlen
  have := rrec_poly (sysB.size S)
  omega

/-! ## The program -/

/-- The input of the fold of run steps: the cap `400 (n + 1)⁶`, the system with no records, and `5 (n + 1)³` ticks. -/
def runFoldInputProgram : Program (System Bool) ((ℕ × (System Bool × List MRecord)) × List Unit) sysB
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding RedB) unitBitEncoding) :=
  let I := sysB
  let fuel : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    unaryMarkers.comp (physicalMonomialBudget sysB 5 3)
  let cap : Program _ ℕ I unaryNatBitEncoding := physicalMonomialBudget sysB 400 6
  let init : Program _ (System Bool × List MRecord) I RedB :=
    (Program.identity I).fanout (constant I (listBitEncoding mrecBits) [])
  (cap.fanout init).fanout fuel

/-- Running the run fold input program returns the fuel bound, the initial state and the fuel. -/
theorem runFoldInputProgram_run (S : System Bool) :
    runFoldInputProgram.run S =
      ((400 * (sysB.size S + 1) ^ 6, (S, [])), List.replicate (5 * (sysB.size S + 1) ^ 3) ()) := by
  simp only [runFoldInputProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    physicalMonomialBudget_run]
  rfl

/-- The state of a capped fold without its cap. -/
def capStateProgram : Program (ℕ × (System Bool × List MRecord)) (System Bool × List MRecord)
    (cappedThreadStateEncoding RedB) RedB :=
  projectSecond unaryNatBitEncoding RedB

/-- Running the program `capStateProgram` on `x` returns `x.2`. -/
@[simp] theorem capStateProgram_run (x : ℕ × (System Bool × List MRecord)) : capStateProgram.run x = x.2 := rfl

/-- **The records of the reduction by run steps as a program**: a capped fold of run steps over `5 (n + 1)³` ticks
with the cap `400 (n + 1)⁶`, `n` the size of the system. -/
def runRecordsProgram : Program (System Bool) (List MRecord) sysB (listBitEncoding mrecBits) :=
  (projectSecond sysB _).comp (capStateProgram.comp
    ((cappedThreadFold RedB unitBitEncoding rstepClient ((([], [], []) : System Bool), [])).comp runFoldInputProgram))

/-- **On a well-formed marked system the program computes the records of the reduction by run steps.** -/
theorem runRecordsProgram_run {S : System Bool} (hS : S.WF) : runRecordsProgram.run S = runRecords S := by
  simp only [runRecordsProgram, Program.comp_run, runFoldInputProgram_run]
  rw [cappedThreadFold_run_of_prefixBound RedB unitBitEncoding rstepClient _ (S, []) _ _ (fun consumed remaining h =>
      rstep_prefixBound hS consumed remaining h)]
  simp only [capStateProgram_run, projectSecond_run]
  show (List.foldl (fun s e => rstepS (s, e)) (S, []) (List.replicate (5 * (sysB.size S + 1) ^ 3) ())).2 = _
  rw [foldl_rstepS]
  exact foldl_rstepT_runRecords hS _ (by rw [List.length_replicate]; exact rFuel_le_size S)

end SymPlGH.Record.Direct.CompileProg
