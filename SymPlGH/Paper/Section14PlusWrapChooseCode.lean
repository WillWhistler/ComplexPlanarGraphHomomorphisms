module

public import SymPlGH.Paper.Section14PlusDirProgram
public import SymPlGH.Paper.Section14PlusDirSteps
public import SymPlGH.Evaluation.Summation.Labelling

/-!
# Lemma 14.36 at the table of `D⁺`: the choice of a wrap and its program

The choice of the fold at a wrap codes two things (proof of Lemma 14.36, Rule 2): the station `H` of the wrapped disc,
among `nH` stations, and a map `f` of the `nD` codes of the directions, which carries the code of the direction of the
wrapped disc to that of the wrap. It is the number `enc f + nD ^ nD · H` (`plusWrapChoice`), `enc f` the base-`nD`
number of the list of the values of `f`; the station and the map are read back off it (`plusWrapChoiceCls`,
`plusWrapChoiceMap`, `plusWrapChoiceStation`).

The choice is printed by a program from a program of the station and `nD` programs of the values of the map
(`plusWrapChooseP`, `plusWrapChooseP_run`). The values of the map are queries of the tables of the recursion along the
program of the string of the wrap (Lemma 14.37 for a string): `plusWrapDirQP`, one query at each code `e` of a
direction, reads the run of the recursion at the datum coded by `e` (`plusWrapDirQP_run_eq`); the state at the inside,
which gives the station of the wrapped disc, is read by `dirNextQueryP` (`dirNextQueryP_run_eq`). With both,
`plusWrapStringChooseP_run` is the choice `(H, f)` with `f` the map of the run of the recursion (`plusWrapStringMap`).

The codes of the fold are laid out so that their direction and top part are those of their projection to the codes
of the directions (`plusCodeDir`, `plusCodeTop`, `plusCodeProj`, `plusCodeRepTop`: the facts `hπ`, `hrep`,
`htopPart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation
  SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run natMulProgram natMulProgram_run)

/-- `0 < n ^ n` for every `n` (`0 ^ 0 = 1`). -/
theorem plusWrap_pow_self_pos (n : ℕ) : 0 < n ^ n := Nat.pow_self_pos

/-! ## The choice of a wrap as a number -/

section Code

variable {nH nD r' : ℕ} (hr : nH * nD ^ nD ≤ r')

/-- **The choice of a wrap** at the code `h` of a station and a map `f` of the codes of the directions: the number
`enc f + nD ^ nD · h`, among the codes of the fold. -/
def plusWrapChoice (h : Fin nH) (f : Fin nD → Fin nD) : Fin r' :=
  Fin.castLE hr (finProdFinEquiv (h, finFunctionFinEquiv f))

theorem plusWrapChoice_val (h : Fin nH) (f : Fin nD → Fin nD) :
    (plusWrapChoice hr h f).val = (∑ i : Fin nD, (f i : ℕ) * nD ^ (i : ℕ)) + nD ^ nD * h.val := by
  simp only [plusWrapChoice, Fin.val_castLE, finProdFinEquiv_apply_val, finFunctionFinEquiv_apply]

variable (nD) in
/-- **The code of the station read off a choice**: the quotient by `nD ^ nD`. -/
def plusWrapChoiceCls (c : Fin r') : ℕ := c.val / nD ^ nD

variable (nD) in
/-- **The map of the codes of the directions read off a choice**: the base-`nD` digits of the remainder by
`nD ^ nD`. -/
def plusWrapChoiceMap (c : Fin r') : Fin nD → Fin nD :=
  finFunctionFinEquiv.symm ⟨c.val % nD ^ nD, Nat.mod_lt _ (plusWrap_pow_self_pos nD)⟩

/-- The code of the station of a choice is the code of the station. -/
theorem plusWrapChoiceCls_choice (h : Fin nH) (f : Fin nD → Fin nD) :
    plusWrapChoiceCls nD (plusWrapChoice hr h f) = h.val := by
  unfold plusWrapChoiceCls plusWrapChoice
  simp only [Fin.val_castLE, finProdFinEquiv_apply_val]
  rw [Nat.add_mul_div_left _ _ (plusWrap_pow_self_pos nD), Nat.div_eq_of_lt (finFunctionFinEquiv f).isLt,
    Nat.zero_add]

/-- The map of a choice is the map. -/
theorem plusWrapChoiceMap_choice (h : Fin nH) (f : Fin nD → Fin nD) :
    plusWrapChoiceMap nD (plusWrapChoice hr h f) = f := by
  unfold plusWrapChoiceMap plusWrapChoice
  have e : (⟨(Fin.castLE hr (finProdFinEquiv (h, finFunctionFinEquiv f))).val % nD ^ nD,
      Nat.mod_lt _ (plusWrap_pow_self_pos nD)⟩ : Fin (nD ^ nD)) = finFunctionFinEquiv f := by
    ext
    simp only [Fin.val_castLE, finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (finFunctionFinEquiv f).isLt]
  rw [e, Equiv.symm_apply_apply]

/-- The map of a choice at the code `e` is the value of the map. -/
theorem plusWrapChoiceMap_choice_apply (h : Fin nH) (f : Fin nD → Fin nD) (e : Fin nD) :
    plusWrapChoiceMap nD (plusWrapChoice hr h f) e = f e := by
  rw [plusWrapChoiceMap_choice]

/-- Two choices are equal exactly when their stations and their maps are. -/
theorem plusWrapChoice_inj {h h' : Fin nH} {f f' : Fin nD → Fin nD} :
    plusWrapChoice hr h f = plusWrapChoice hr h' f' ↔ h = h' ∧ f = f' := by
  constructor
  · intro e
    refine ⟨Fin.ext ?_, ?_⟩
    · rw [← plusWrapChoiceCls_choice hr h f, ← plusWrapChoiceCls_choice hr h' f', e]
    · rw [← plusWrapChoiceMap_choice hr h f, ← plusWrapChoiceMap_choice hr h' f', e]
  · rintro ⟨rfl, rfl⟩
    rfl

variable {Cls : Type} [Fintype Cls]

/-- **The choice of a wrap at a station** `ω` of a finite set of stations and a map `f`. -/
def plusWrapChoiceOf (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω : Cls) (f : Fin nD → Fin nD) : Fin r' :=
  plusWrapChoice hrC (Fintype.equivFin Cls ω) f

variable (nD) in
/-- **The station read off a choice**, `ω₀` where the code of the station is out of range. -/
def plusWrapChoiceStation (ω₀ : Cls) (c : Fin r') : Cls :=
  if h : plusWrapChoiceCls nD c < Fintype.card Cls then (Fintype.equivFin Cls).symm ⟨_, h⟩ else ω₀

/-- The station of the choice at a station is that station. -/
theorem plusWrapChoiceStation_choiceOf (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω₀ ω : Cls)
    (f : Fin nD → Fin nD) : plusWrapChoiceStation nD ω₀ (plusWrapChoiceOf hrC ω f) = ω := by
  unfold plusWrapChoiceStation plusWrapChoiceOf
  have e := plusWrapChoiceCls_choice hrC (Fintype.equivFin Cls ω) f
  have hlt : plusWrapChoiceCls nD (plusWrapChoice hrC (Fintype.equivFin Cls ω) f) < Fintype.card Cls := by
    rw [e]; exact (Fintype.equivFin Cls ω).isLt
  simp only [hlt, ↓reduceDIte]
  have e' : (⟨plusWrapChoiceCls nD (plusWrapChoice hrC (Fintype.equivFin Cls ω) f), by
      rw [e]; exact (Fintype.equivFin Cls ω).isLt⟩ : Fin (Fintype.card Cls)) = Fintype.equivFin Cls ω := Fin.ext e
  rw [e', Equiv.symm_apply_apply]

/-- The map of the choice at a station is the map. -/
theorem plusWrapChoiceMap_choiceOf (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω : Cls) (f : Fin nD → Fin nD) :
    plusWrapChoiceMap nD (plusWrapChoiceOf hrC ω f) = f :=
  plusWrapChoiceMap_choice hrC _ f

end Code

/-! ## The program of the choice of a wrap -/

section Program

variable {I : Type} {eI : BitEncoding I} (nD : ℕ) (qP : ℕ → Program I ℕ eI natBitEncoding)

/-- **The base-`nD` number of the first `m` values of the queries** `qP e`: `∑_{e < m} qP e · nD ^ e`, with `m`
queries. -/
def plusWrapDigitsP : ℕ → Program I ℕ eI natBitEncoding
  | 0 => natProgram 0
  | m + 1 => addP (plusWrapDigitsP m) (natMulProgram (qP m) (natProgram (nD ^ m)))

theorem plusWrapDigitsP_run (i : I) : ∀ m : ℕ,
    (plusWrapDigitsP nD qP m).run i = ∑ e ∈ Finset.range m, (qP e).run i * nD ^ e
  | 0 => by simp [plusWrapDigitsP]
  | m + 1 => by
      rw [plusWrapDigitsP, addP_run, plusWrapDigitsP_run i m, natMulProgram_run, natProgram_run,
        Finset.sum_range_succ]

variable {r' : ℕ} (hpos : 0 < r') (clP : Program I ℕ eI natBitEncoding)

/-- **The program of the choice of a wrap**: from the program `clP` of the code of the station and the `nD` queries
`qP e` of the values of the map at the codes `e` of the directions, the choice `enc f + nD ^ nD · H` among the codes of
the fold. -/
def plusWrapChooseP : Program I (Fin r') eI (finBitEncoding r') :=
  (toFinProgram r' hpos).comp (addP (plusWrapDigitsP nD qP nD) (natMulProgram (natProgram (nD ^ nD)) clP))

/-- **The program of the choice prints the choice** `(h, f)` where the program of the station prints the code `h`
and the query at each code `e` of a direction prints `f e`. -/
theorem plusWrapChooseP_run {nH : ℕ} (hr : nH * nD ^ nD ≤ r') (i : I) (h : Fin nH) (f : Fin nD → Fin nD)
    (hcl : clP.run i = h.val) (hq : ∀ e : Fin nD, (qP e).run i = (f e).val) :
    (plusWrapChooseP nD qP hpos clP).run i = plusWrapChoice hr h f := by
  have hv : (plusWrapDigitsP nD qP nD).run i + nD ^ nD * clP.run i = (plusWrapChoice hr h f).val := by
    rw [plusWrapChoice_val, plusWrapDigitsP_run, hcl, ← Fin.sum_univ_eq_sum_range (fun e => (qP e).run i * nD ^ e)]
    simp only [hq]
  unfold plusWrapChooseP
  rw [Program.comp_run, addP_run, natMulProgram_run, natProgram_run, hv,
    toFinProgram_run r' hpos _ (plusWrapChoice hr h f).isLt]

/-- **The program of the choice at a station** of a finite set prints the choice at the station. -/
theorem plusWrapChooseP_run_of {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * nD ^ nD ≤ r') (i : I) (ω : Cls)
    (f : Fin nD → Fin nD) (hcl : clP.run i = (Fintype.equivFin Cls ω).val) (hq : ∀ e : Fin nD, (qP e).run i = (f e).val) :
    (plusWrapChooseP nD qP hpos clP).run i = plusWrapChoiceOf hrC ω f :=
  plusWrapChooseP_run nD qP hpos clP hrC i _ f hcl hq

end Program

/-! ## The queries of the tables of the recursion along the program -/

section Query

local notation "𝐍" => natBitEncoding
local notation "𝐋" => listBitEncoding natBitEncoding
local notation "𝐋𝐋" => listBitEncoding (listBitEncoding natBitEncoding)

variable (nG nS nD : ℕ) (mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍) {I : Type} (eI : BitEncoding I)
  (entriesP : Program I (List (List ℕ)) eI 𝐋𝐋) (c dd : ℕ)

/-- **The state at the inside read off the tables at codes given by programs.** -/
def dirNextQueryP (Y b a s : Program I ℕ eI 𝐍) : Program I ℕ eI 𝐍 :=
  getDP (addP (natProgram (2 * (nG * (nS * nD))))
      (addP (natMulProgram (addP (natMulProgram b (natProgram nG)) a) (natProgram nS)) s))
    (getDP Y (dirTablesP nG nS nD mulP actP stepP nextP eI entriesP c dd) []) 0

/-- **The query of the state reads the state off the tables of the nodes.** -/
theorem dirNextQueryP_run (Y b a s : Program I ℕ eI 𝐍) (x : I)
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd) :
    (dirNextQueryP nG nS nD mulP actP stepP nextP eI entriesP c dd Y b a s).run x =
      lookNext nG nS nD (dirTableSteps nG nS nD mulP.run actP.run stepP.run nextP.run (entriesP.run x))
        (Y.run x) (b.run x) (a.run x) (s.run x) := by
  simp only [dirNextQueryP, getDP_run, addP_run, natMulProgram_run, natProgram_run,
    dirTablesP_run nG nS nD mulP actP stepP nextP eI entriesP c dd x hcap, lookNext, nextIdx]

/-- **The query of a run at the code `e` of a datum**: the run read off the tables at the node, the side, the
bijection and the state given by programs, and the datum coded by `e`. -/
def plusWrapDirQP (Y b a s : Program I ℕ eI 𝐍) (e : ℕ) : Program I ℕ eI 𝐍 :=
  dirQueryP nG nS nD mulP actP stepP nextP eI entriesP c dd Y b a s (natProgram e)

variable {nG nS nD nN : ℕ} {mulP actP stepP nextP : Program (List ℕ) ℕ 𝐋 𝐍} {I : Type} {eI : BitEncoding I}
  {entriesP : Program I (List (List ℕ)) eI 𝐋𝐋} {c dd : ℕ}
  {Dg : RibbonDiagram} {Z G Nm S Δ : Type*} [Group G] [SMul G Nm] {lv : Z → ℕ → G} {nu : ℕ → Z → Nm}
  {next : ℕ × Nm × Bool → S → S} {step : ℕ × Nm × Bool → S → Δ → Δ}
  {encG : G → Fin nG} {encN : Nm → Fin nN} {encS : S → Fin nS} {encD : Δ → Fin nD}

/-- **The query of the state computes the state at the inside of a node** (the proof of Lemma 14.37, Rule 2 for a
string): under the hypotheses of `dirQueryP_run_eq`, the query of the state is the code of `stringNext` at the node
and the key. -/
theorem dirNextQueryP_run_eq
    (hmul : ∀ a g : G, mulP.run [(encG a : ℕ), (encG g : ℕ)] = encG (a * g))
    (hact : ∀ (a : G) (x : Nm), actP.run [(encG a : ℕ), (encN x : ℕ)] = encN (a • x))
    (fac : ℕ → ℕ)
    (hstep : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ),
      stepP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d))
    (hnext : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S),
      nextP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] = encS (next (Y, x, b) s))
    (x : I) (z : Z) (N : ℕ) (hent : entriesP.run x = (List.range N).map (nodeEntry Dg lv nu encG encN fac z))
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd)
    (Yp bp ap sp : Program I ℕ eI 𝐍) {Y : ℕ} (hY : Y < N) (hYp : Yp.run x = Y) {b : Bool} (hbp : bp.run x = b.toNat)
    {a : G} (hap : ap.run x = encG a) {s : S} (hsp : sp.run x = encS s) :
    (dirNextQueryP nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp).run x =
      encS (stringNext Dg lv nu next b Y a z s) := by
  rw [dirNextQueryP_run nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp x hcap, hent, hYp, hbp, hap, hsp]
  obtain ⟨hl, hg⟩ := dirTableSteps_good (D := Dg) (lv := lv) (nu := nu) (next := next) (step := step) (encG := encG)
    (encN := encN) (encS := encS) (encD := encD) hmul hact fac hstep hnext z N
  exact (hg Y (by rw [hl]; exact hY)).2 b a s

/-- **The map of the codes of the directions of a string**: at the code `e` of a direction, the code of the run of
the recursion along the program at the datum `decD e` (the direction of the wrap from that of the wrapped disc, Rule
2 applied once for each letter). -/
def plusWrapStringMap (Dg : RibbonDiagram) (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (next : ℕ × Nm × Bool → S → S)
    (step : ℕ × Nm × Bool → S → Δ → Δ) (encD : Δ → Fin nD) (decD : Fin nD → Δ) (b : Bool) (Y : ℕ) (a : G) (z : Z)
    (s : S) : Fin nD → Fin nD :=
  fun e => encD (stringRun Dg lv nu next step b Y a z s (decD e))

/-- **The query of a run at the code of a direction is the map of the string** at that code, under the hypotheses of
`dirQueryP_run_eq`, when `e` is the code of `decD e`. -/
theorem plusWrapDirQP_run_eq
    (hmul : ∀ a g : G, mulP.run [(encG a : ℕ), (encG g : ℕ)] = encG (a * g))
    (hact : ∀ (a : G) (x : Nm), actP.run [(encG a : ℕ), (encN x : ℕ)] = encN (a • x))
    (fac : ℕ → ℕ)
    (hstep : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ),
      stepP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d))
    (hnext : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S),
      nextP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] = encS (next (Y, x, b) s))
    (x : I) (z : Z) (N : ℕ) (hent : entriesP.run x = (List.range N).map (nodeEntry Dg lv nu encG encN fac z))
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd)
    (Yp bp ap sp : Program I ℕ eI 𝐍) {Y : ℕ} (hY : Y < N) (hYp : Yp.run x = Y) {b : Bool} (hbp : bp.run x = b.toNat)
    {a : G} (hap : ap.run x = encG a) {s : S} (hsp : sp.run x = encS s) (decD : Fin nD → Δ)
    (hdec : ∀ e, encD (decD e) = e) (e : Fin nD) :
    (plusWrapDirQP nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp e).run x =
      (plusWrapStringMap Dg lv nu next step encD decD b Y a z s e).val := by
  unfold plusWrapDirQP plusWrapStringMap
  exact dirQueryP_run_eq hmul hact fac hstep hnext x z N hent hcap Yp bp ap sp
    (natProgram e) hY hYp hbp hap hsp (by rw [natProgram_run, hdec])

/-- **The program of the choice of a wrap with the queries of the string** prints the choice `(H, f)`, `f` the map
of the string (`plusWrapStringMap`), when the program of the station prints the code of the station `H`: the values of
the map are the `nD` queries `plusWrapDirQP` of the run of the recursion along the program. -/
theorem plusWrapStringChooseP_run
    (hmul : ∀ a g : G, mulP.run [(encG a : ℕ), (encG g : ℕ)] = encG (a * g))
    (hact : ∀ (a : G) (x : Nm), actP.run [(encG a : ℕ), (encN x : ℕ)] = encN (a • x))
    (fac : ℕ → ℕ)
    (hstep : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ),
      stepP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d))
    (hnext : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S),
      nextP.run [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] = encS (next (Y, x, b) s))
    (x : I) (z : Z) (N : ℕ) (hent : entriesP.run x = (List.range N).map (nodeEntry Dg lv nu encG encN fac z))
    (hcap : ∀ consumed remaining, entriesP.run x = consumed ++ remaining →
      𝐋𝐋.size (stateAfter (dirClientP nG nS nD mulP actP stepP nextP).run [] consumed) ≤
        c * (eI.size x + 1) ^ dd)
    (Yp bp ap sp : Program I ℕ eI 𝐍) {Y : ℕ} (hY : Y < N) (hYp : Yp.run x = Y) {b : Bool} (hbp : bp.run x = b.toNat)
    {a : G} (hap : ap.run x = encG a) {s : S} (hsp : sp.run x = encS s) (decD : Fin nD → Δ)
    (hdec : ∀ e, encD (decD e) = e) {r' : ℕ} (hpos : 0 < r') (clP : Program I ℕ eI 𝐍) {Cls : Type} [Fintype Cls]
    (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω : Cls) (hcl : clP.run x = (Fintype.equivFin Cls ω).val) :
    (plusWrapChooseP nD (plusWrapDirQP nG nS nD mulP actP stepP nextP eI entriesP c dd Yp bp ap sp) hpos clP).run x =
      plusWrapChoiceOf hrC ω (plusWrapStringMap Dg lv nu next step encD decD b Y a z s) :=
  plusWrapChooseP_run_of nD _ hpos clP hrC x ω _ hcl
    (plusWrapDirQP_run_eq hmul hact fac hstep hnext x z N hent hcap Yp bp ap sp hY hYp hbp hap hsp decD hdec)

end Query

/-! ## The layout of the codes of the fold -/

section Layout

variable {nR nP r' : ℕ} {V P : Type}

/-- The number of the codes of the directions is positive. -/
theorem plusCode_nD_pos (hP : 0 < nP) (hR : 0 < nR) : 0 < nR * nP := Nat.mul_pos hR hP

variable (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → V) (tops : Fin nP → P)

/-- **The projection of a code of the fold to the codes of the directions**: its remainder by `nR · nP`. -/
def plusCodeProj (hP : 0 < nP) (hR : 0 < nR) (c : Fin r') : Fin (nR * nP) := ⟨c.val % (nR * nP), Nat.mod_lt _ (plusCode_nD_pos hP hR)⟩

/-- **The direction of a code of the fold**: the direction `dirs` at the quotient by `nP` of its projection. -/
def plusCodeDir (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → V) (c : Fin r') : V :=
  dirs ⟨c.val % (nR * nP) / nP, Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm nP nR]; exact Nat.mod_lt _ (plusCode_nD_pos hP hR))⟩

/-- **The top part of a code of the fold**: the top label `tops` at its remainder by `nP`. -/
def plusCodeTop (hP : 0 < nP) (tops : Fin nP → P) (c : Fin r') : P := tops ⟨c.val % nP, Nat.mod_lt _ hP⟩

/-- **The code of the fold with the direction of `k` and the top label `tops g`**. -/
def plusCodeRepTop (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (k : Fin r') (g : Fin nP) : Fin r' :=
  Fin.castLE hD (finProdFinEquiv (⟨k.val % (nR * nP) / nP, Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm nP nR]; exact Nat.mod_lt _ (plusCode_nD_pos hP hR))⟩, g))

/-- **The direction and the top part of a code are those of its projection** (the fact `hπ`). -/
theorem plusCode_hπ (c : Fin r') :
    plusCodeDir hP hR dirs c = plusCodeDir hP hR dirs (Fin.castLE hD (plusCodeProj hP hR c)) ∧
      plusCodeTop hP tops c = plusCodeTop hP tops (Fin.castLE hD (plusCodeProj hP hR c)) := by
  refine ⟨?_, ?_⟩
  · unfold plusCodeDir plusCodeProj
    congr 2
    simp only [Fin.val_castLE, Nat.mod_mod]
  · unfold plusCodeTop plusCodeProj
    congr 2
    simp only [Fin.val_castLE]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left nR rfl)]

/-- The value of the code with a direction and a top label. -/
theorem plusCodeRepTop_val (k : Fin r') (g : Fin nP) :
    (plusCodeRepTop hD hP hR k g).val = g.val + nP * (k.val % (nR * nP) / nP) := by
  simp only [plusCodeRepTop, Fin.val_castLE, finProdFinEquiv_apply_val]

/-- **The code with the direction of `k` has the direction of `k`** (the fact `hrep`). -/
theorem plusCode_hrep (k : Fin r') (g : Fin nP) :
    plusCodeDir hP hR dirs (plusCodeRepTop hD hP hR k g) = plusCodeDir hP hR dirs k := by
  unfold plusCodeDir
  congr 2
  have hlt : g.val + nP * (k.val % (nR * nP) / nP) < nR * nP :=
    (finProdFinEquiv (⟨k.val % (nR * nP) / nP, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm nP nR]; exact Nat.mod_lt _ (plusCode_nD_pos hP hR))⟩, g)).isLt
  rw [plusCodeRepTop_val, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt g.isLt, Nat.zero_add]

/-- **The code with the top label `tops g` has the top part `tops g`** (the fact `htopPart`). -/
theorem plusCode_htopPart (k : Fin r') (g : Fin nP) :
    plusCodeTop hP tops (plusCodeRepTop hD hP hR k g) = tops g := by
  unfold plusCodeTop
  congr 1
  ext
  simp only [plusCodeRepTop_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.isLt]

end Layout

end SymPlGH.Paper.Section14Record
