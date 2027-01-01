module

public import SymPlGH.Paper.Section14PlusC1Q1NameChain
public import SymPlGH.Paper.Section14PlusC1BankKeyLamWin
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintRaw
public import SymPlGH.Complexity.Structured.Finite

/-!
# The prescription read off a local label of an entry of Rule 1, as a program (proof of Lemma 14.36)

At an entry of Rule 1 whose local tensor has the local variables `vL` and the readers `rL` (local coordinates), and the
hidden readers kept (not colour readers) `hL` in the order of their coordinates, a local label `l` determines the codes
at the variables and the names at the kept hidden readers: the code of the variable at the place `a` of `vL` is the name
of the label at the place `P0 + a` of its name component (`c1PairNames`), the name at the hidden reader at the place
`t` of `hL` is decoded from the two atom blocks of the hidden turn `t` and the code at the place `P1 + t`
(`c1Q1NameDec`).

* `c1CodeF`, `c1NameDecW`, `c1NameF`: **the codes and the names read off a local label** (the functions `codeF`,
  `nameF` of `c1PresOf`);
* `c1PresW`, `c1PresW_eq`: **the prescription on the local coordinates**, equal to `c1PresOf` at the coordinates of
  the local tensor when `vL` lists the variables of the text there, in the order of `jsT`, and `rL` the readers;
* `c1PresFin`, `c1PresP`, `c1PresP_run`: **the prescription as a program** on the local coordinate, the local label and
  the entry, from programs of the lists and of the numbers of the key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (idxOfProgram idxOfProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The untyped datum. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The number of the label codes. -/
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))

/-! ## The codes and the names read off a local label -/

/-- **The code of a variable read off a local label**: the name of the label at the place `P0 + a` of its name
component (of length `nN`), `a` the place of the variable in `jsT`. -/
def c1CodeF (r₁ r₂ nN P0 : ℕ) (jsT : List ℕ) {r' n : ℕ} (l : Fin r') (J : Fin n) : Fin 𝐭𝐥 :=
  (List.ofFn (c1PairNames X r₁ r₂ nN l)).getD (P0 + jsT.idxOf (J : ℕ)) (textLabelCode (𝐓𝐃) 1)

/-- **The name at a local coordinate read off a local label**: at the kept hidden reader at the place `t` of `hL`, the
name decoded from the atom blocks of the hidden turn `t` of a label with `nA` atoms and `nN` names, with the code at
the place `P1 + t` and the sort `sL[t]` of the reader of its start; the code of `1` elsewhere. -/
def c1NameDecW (r₁ r₂ nA nN P1 : ℕ) (hL : List ℕ) (sL : List (𝐓𝐃).sorts) (s₀ : (𝐓𝐃).sorts) {r' : ℕ} (l : Fin r')
    (k : ℕ) : Fin 𝐭𝐥 :=
  if k ∈ hL then c1Q1NameDec X r₁ r₂ nA nN (hL.idxOf k) (P1 + hL.idxOf k) (sL.getD (hL.idxOf k) s₀) l
  else textLabelCode (𝐓𝐃) 1

/-- **The name at a coordinate of the text read off a local label**, for a local tensor whose coordinates start after
`o`. -/
def c1NameF (r₁ r₂ nA nN P1 : ℕ) (hL : List ℕ) (sL : List (𝐓𝐃).sorts) (s₀ : (𝐓𝐃).sorts) (o : ℕ) {r' : ℕ}
    (l : Fin r') (i : ℕ) : Fin 𝐭𝐥 :=
  c1NameDecW X r₁ r₂ nA nN P1 hL sL s₀ l (i - 1 - o)

/-- **The prescription at a local coordinate read off a local label**: at the local variable at the place `a` of
`vL` the code at the place `P0 + a` of the name component, at every other reader of `rL` the name `c1NameDecW`, none
elsewhere. -/
def c1PresW (r₁ r₂ nA nN P0 P1 : ℕ) (vL rL hL : List ℕ) (sL : List (𝐓𝐃).sorts) (s₀ : (𝐓𝐃).sorts) {r' : ℕ}
    (l : Fin r') (k : ℕ) : Option (Fin 𝐭𝐥) :=
  if k ∈ vL then some ((List.ofFn (c1PairNames X r₁ r₂ nN l)).getD (P0 + vL.idxOf k) (textLabelCode (𝐓𝐃) 1))
  else if k ∈ rL then some (c1NameDecW X r₁ r₂ nA nN P1 hL sL s₀ l k) else none

/-- **The prescription on the local coordinates is the prescription read off the local label** (`c1PresOf`) at the
coordinates `o + 1, …, o + A` of the local tensor, when the local variables `vL` are the coordinates of the variables of
the text there, the place of each in `vL` its place in `jsT`, and the local coordinates off `vL` in `rL` the readers. -/
theorem c1PresW_eq {E : Expr (𝐔).signature [] []} {ps : List ℕ} (r₁ r₂ nA nN P0 P1 : ℕ) (vL rL hL jsT : List ℕ)
    (sL : List (𝐓𝐃).sorts) (s₀ : (𝐓𝐃).sorts) {r' : ℕ} (l : Fin r') (o A : ℕ)
    (hv : ∀ k < A, (k ∈ vL ↔ ∃ J : Fin ps.length, ps.get J = k + 1 + o))
    (hjs : ∀ (J : Fin ps.length) (k : ℕ), k < A → ps.get J = k + 1 + o → jsT.idxOf (J : ℕ) = vL.idxOf k)
    (hr : ∀ k < A, k ∉ vL → (k ∈ rL ↔ ∃ x, (𝐓𝐋𝐔).kindAt 1 E (k + 1 + o) = .reader x))
    {k : ℕ} (hk : k < A) :
    c1PresW X r₁ r₂ nA nN P0 P1 vL rL hL sL s₀ l k =
      c1PresOf E ps (c1CodeF X r₁ r₂ nN P0 jsT) (c1NameF X r₁ r₂ nA nN P1 hL sL s₀ o) l (k + 1 + o) := by
  unfold c1PresOf c1PresW
  by_cases hvk : k ∈ vL
  · obtain ⟨J, hJ⟩ := (hv k hk).1 hvk
    have hex : ∃ j : Fin ps.length, ps.get j = k + 1 + o := ⟨J, hJ⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hvk), dite_eq_left_of_eq_true (eq_true hex)]
    unfold c1CodeF
    rw [hjs _ k hk (Classical.choose_spec hex)]
  · have hnex : ¬ ∃ j : Fin ps.length, ps.get j = k + 1 + o := fun ⟨J, hJ⟩ => hvk ((hv k hk).2 ⟨J, hJ⟩)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvk), dite_eq_right_of_eq_false (eq_false hnex)]
    by_cases hrk : k ∈ rL
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrk), ite_eq_left_of_eq_true _ _ (eq_true ((hr k hk hvk).1 hrk))]
      unfold c1NameF
      congr 2
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrk), ite_eq_right_of_eq_false _ _ (eq_false fun h => hrk ((hr k hk hvk).2 h))]

/-! ## The prescription as a program -/

/-- **The prescription at bounded data**: at the local label `l`, whether the coordinate is a local variable, a reader
and a kept hidden reader, the numbers `nA`, `nN` of the atoms and the names, the places `pv` (of the code of the
variable), `t` (of the hidden turn) and `ph` (of the code at its start) in the label, and the sort `s` of the start. -/
def c1PresFin (r₁ r₂ r B : ℕ) (x : Fin r × Bool × Bool × Bool × Fin B × Fin B × Fin B × Fin B × Fin B × (𝐓𝐃).sorts) :
    Option (Fin 𝐭𝐥) :=
  if x.2.1 then some ((List.ofFn (c1PairNames X r₁ r₂ (x.2.2.2.2.2.1 : ℕ) x.1)).getD (x.2.2.2.2.2.2.1 : ℕ)
    (textLabelCode (𝐓𝐃) 1))
  else if x.2.2.1 then some (if x.2.2.2.1 then c1Q1NameDec X r₁ r₂ (x.2.2.2.2.1 : ℕ) (x.2.2.2.2.2.1 : ℕ)
      (x.2.2.2.2.2.2.2.1 : ℕ) (x.2.2.2.2.2.2.2.2.1 : ℕ) x.2.2.2.2.2.2.2.2.2 x.1 else textLabelCode (𝐓𝐃) 1)
  else none

section Program

variable {I : Type} {eI : BitEncoding I} (vLP rLP hLP : Program I (List ℕ) eI (listBitEncoding NB))
  (sLP : Program I (List (𝐓𝐃).sorts) eI (listBitEncoding (finTypeBits (𝐓𝐃).sorts)))
  (nAP nNP P0P P1P : Program I ℕ eI NB)

/-- The entry of the input of the prescription program. -/
abbrev c1PresY : Program (ℕ × (ℕ × I)) I (prodBitEncoding NB (prodBitEncoding NB eI)) eI :=
  (projectSecond NB eI).comp (projectSecond NB _)

/-- The local coordinate of the input of the prescription program. -/
abbrev c1PresK : Program (ℕ × (ℕ × I)) ℕ (prodBitEncoding NB (prodBitEncoding NB eI)) NB := projectFirst NB _

/-- Membership of the local coordinate in a list of the entry, as a program. -/
def c1PresMem (lP : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program (ℕ × (ℕ × I)) Bool (prodBitEncoding NB (prodBitEncoding NB eI)) BB :=
  ltP (idxOfProgram c1PresK (lP.comp c1PresY)) (lengthProgram (lP.comp c1PresY))

theorem c1PresMem_run (lP : Program I (List ℕ) eI (listBitEncoding NB)) (k l : ℕ) (y : I) :
    (c1PresMem lP).run (k, (l, y)) = decide (k ∈ lP.run y) := by
  simp only [c1PresMem, ltP_run, idxOfProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

/-- **The prescription read off a local label, as a program** on the local coordinate `k`, the local label `l` and the
entry `y`, from programs of the local variables `vLP`, the readers `rLP`, the kept hidden readers `hLP`, the sorts of
their starts `sLP`, the numbers of the atoms and of the names `nAP`, `nNP` and the places `P0P`, `P1P` of the first code
of a variable and of a start in the name component; every number is read below the bound `B`. -/
def c1PresP (r₁ r₂ r B : ℕ) (hr : 0 < r) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) :
    Program (ℕ × (ℕ × I)) (Option (Fin 𝐭𝐥)) (prodBitEncoding NB (prodBitEncoding NB eI))
      (optionBitEncoding (finBitEncoding 𝐭𝐥)) :=
  let fB := fun (p : Program (ℕ × (ℕ × I)) ℕ (prodBitEncoding NB (prodBitEncoding NB eI)) NB) =>
    (TreePrint.toFinProgram B hB).comp p
  let on := fun (p : Program I ℕ eI NB) => p.comp c1PresY
  let ih := idxOfProgram c1PresK (hLP.comp c1PresY)
  (ofFiniteDomain _ (optionBitEncoding (finBitEncoding 𝐭𝐥)) (c1PresFin X r₁ r₂ r B)).comp
    (((TreePrint.toFinProgram r hr).comp ((projectFirst NB eI).comp (projectSecond NB _))).fanout
      ((c1PresMem vLP).fanout ((c1PresMem rLP).fanout ((c1PresMem hLP).fanout
        ((fB (on nAP)).fanout ((fB (on nNP)).fanout
          ((fB (addP (on P0P) (idxOfProgram c1PresK (vLP.comp c1PresY)))).fanout
            ((fB ih).fanout ((fB (addP (on P1P) ih)).fanout (getDP ih (sLP.comp c1PresY) s₀))))))))))

/-- **The prescription program prints the prescription on the local coordinates** at a local label below `r`, when
the numbers of the atoms and of the names and the places read are below the bound `B`. -/
theorem c1PresP_run (r₁ r₂ r B : ℕ) (hr : 0 < r) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) (y : I)
    (hA : nAP.run y < B) (hN : nNP.run y < B) (hv : ∀ a < (vLP.run y).length, P0P.run y + a < B)
    (hh : ∀ t < (hLP.run y).length, P1P.run y + t < B) (l : Fin r) (k : ℕ) :
    (c1PresP X vLP rLP hLP sLP nAP nNP P0P P1P r₁ r₂ r B hr hB s₀).run (k, ((l : ℕ), y)) =
      c1PresW X r₁ r₂ (nAP.run y) (nNP.run y) (P0P.run y) (P1P.run y) (vLP.run y) (rLP.run y) (hLP.run y)
        (sLP.run y) s₀ l k := by
  have fv : ∀ (n : ℕ) (h : n < B), TreePrint.toFinVal B hB n = ⟨n, h⟩ := fun n h => by
    unfold TreePrint.toFinVal; rw [dite_eq_left_of_eq_true (eq_true h)]
  have fl : TreePrint.toFinVal r hr (l : ℕ) = l := by
    unfold TreePrint.toFinVal; rw [dite_eq_left_of_eq_true (eq_true l.isLt)]
  simp only [c1PresP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, TreePrint.toFinProgram_run,
    projectFirst_run, projectSecond_run, c1PresMem_run, addP_run, idxOfProgram_run, getDP_run, fl]
  rw [fv _ hA, fv _ hN]
  by_cases hvk : k ∈ vLP.run y
  · have hlt := List.idxOf_lt_length_iff.mpr hvk
    rw [fv _ (hv _ hlt)]
    unfold c1PresFin c1PresW
    simp only [hvk, decide_true, ite_true]
  · by_cases hrk : k ∈ rLP.run y
    · by_cases hhk : k ∈ hLP.run y
      · have hlt := List.idxOf_lt_length_iff.mpr hhk
        have h1 := hh _ hlt
        rw [fv _ h1, fv (List.idxOf k (hLP.run y)) (by omega)]
        unfold c1PresFin c1PresW c1NameDecW
        simp only [hvk, hrk, hhk, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
      · unfold c1PresFin c1PresW c1NameDecW
        simp only [hvk, hrk, hhk, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    · unfold c1PresFin c1PresW
      simp only [hvk, hrk, decide_false, Bool.false_eq_true, ite_false]

end Program

end SymPlGH.Paper.Section14Record
