module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCatalogue
public import SymPlGH.Paper.Section14PlusDiscList

/-!
# The keys of the discs in the catalogue of the fold of Lemma 14.36

After the names and the slots, the catalogue of the label keys has one block of three keys for every disc of the
pruned family of `D⁺`, in the order of the list of the fold (`plusDiscList`, from the innermost outwards), shared by
its stations: the key of the pattern of its port; the key of the local labels of its local tensor, for a disc of
Rule 1 with a local tensor; the key of the bijection `a_o` at the occurrence of its wrap, for a disc of Rule 2 wrapped by a nonempty string; the
empty key in the places a disc does not use. So the key of a disc is at index arithmetic (`catDiscBlock_getD`).

* `localLabKey`, `aoKey`, `discKeys`, `catDiscBlock`: the keys and the block of the discs;
* `catDiscBlock_getD`: **the keys at the places of the disc number `i`**;
* `catDiscBlockP`, `catDiscBlockP_run`: the block as a program, from programs of the entries of the pruned family and of
  their keys;
* `catKeyBound`, `catKeyBound_le`, `catKeyBoundP`: the largest length of a key of a catalogue.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run
  mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run consP consP_run singleProgram
  singleProgram_run)

/-! ## The keys of the discs -/

section Keys

variable {Sl : Type} [Fintype Sl]

/-- The slots, listed. -/
def discSlotsL : List Sl := (Finset.univ : Finset Sl).toList

/-- **The key of the local labels** at the reader variables `js` of the text. -/
def localLabKey (x₀ : Sl) (js : List ℕ) : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)) :=
  js.map fun j => ((4, 0, [], 0, 0), (true, j, x₀))

/-- **The key of the bijection `a_o` of the occurrence `(Y, s, o)`**, read at every fixed slot. -/
def aoKey (a : ℕ × List (ℕ × ℕ) × ℕ) : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)) :=
  (discSlotsL (Sl := Sl)).map fun x => ((1, a.1, a.2.1, a.2.2, 0), (false, 0, x))

variable {W A : Type} (x₀ : Sl)
  (portKey : Disc W A → List Step → List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)))
  (locVars : Term W A → List ℕ) (wrapOcc : Disc W A → List Step → Option (ℕ × List (ℕ × ℕ) × ℕ))

/-- The key of the local labels of a disc: that of its local tensor for a disc of Rule 1 with one, empty otherwise. -/
def discLocalKey : Disc W A → List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))
  | .local _ (some l) _ => localLabKey x₀ (locVars l)
  | _ => []

/-- The key of the wrap of a disc: the bijection `a_o` at the occurrence of the wrap for a disc of Rule 2 wrapped
by a nonempty string, when the occurrence is given; empty otherwise. -/
def discWrapKey (δ : Disc W A) (p : List Step) : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)) :=
  match δ with
  | .wrap _ X _ _ => if X.isEmpty then [] else ((wrapOcc δ p).map aoKey).getD []
  | _ => []

/-- **The three keys of a disc at its position**: its port, its local labels, its wrap. -/
def discKeys (e : Disc W A × List Step) : List (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) :=
  [portKey e.1 e.2, discLocalKey x₀ locVars e.1, discWrapKey wrapOcc e.1 e.2]

/-- **The block of the discs**: the three keys of every disc of the pruned family, in the order of the list of the
fold. -/
def catDiscBlock (Δ : Disc W A) (leaf : Disc W A → Bool) :
    List (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) :=
  ((discPrunedFamily leaf Δ).reverse).flatMap (discKeys x₀ portKey locVars wrapOcc)

theorem discLength_flatMap_three {E B : Type} (f : E → List B) (hf : ∀ e, (f e).length = 3) :
    ∀ l : List E, (l.flatMap f).length = 3 * l.length
  | [] => rfl
  | e :: l => by rw [List.flatMap_cons, List.length_append, hf, discLength_flatMap_three f hf l]; simp; omega

theorem discGetD_flatMap_three {E B : Type} (f : E → List B) (hf : ∀ e, (f e).length = 3) (d : B) :
    ∀ (l : List E) (i t : ℕ) (hi : i < l.length), t < 3 →
      (l.flatMap f).getD (3 * i + t) d = (f (l.get ⟨i, hi⟩)).getD t d
  | [], i, t, hi, _ => by simp at hi
  | e :: l, 0, t, _, ht => by
      rw [List.flatMap_cons, List.getD_append _ _ _ _ (by rw [hf]; omega)]
      simp
  | e :: l, i + 1, t, hi, ht => by
      rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
        show 3 * (i + 1) + t - 3 = 3 * i + t by omega]
      exact discGetD_flatMap_three f hf d l i t (by simpa using hi) ht

theorem length_catDiscBlock (Δ : Disc W A) (leaf : Disc W A → Bool) :
    (catDiscBlock x₀ portKey locVars wrapOcc Δ leaf).length = 3 * (discPrunedFamily leaf Δ).length := by
  rw [catDiscBlock, discLength_flatMap_three _ (fun _ => rfl), List.length_reverse]

/-- **The keys at the places of the disc number `i`** of the reversed pruned family, after a prefix of length `n`:
its port at `n + 3 i`, its local labels at `n + 3 i + 1`, its wrap at `n + 3 i + 2`. -/
theorem catDiscBlock_getD (Δ : Disc W A) (leaf : Disc W A → Bool) (pre : List (List
    ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)))) (i : ℕ) (hi : i < (discPrunedFamily leaf Δ).reverse.length)
    (t : ℕ) (ht : t < 3) :
    (pre ++ catDiscBlock x₀ portKey locVars wrapOcc Δ leaf).getD (pre.length + (3 * i + t)) [] =
      (discKeys x₀ portKey locVars wrapOcc ((discPrunedFamily leaf Δ).reverse.get ⟨i, hi⟩)).getD t [] := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, catDiscBlock,
    discGetD_flatMap_three _ (fun _ => rfl) _ _ i t hi ht]

end Keys

/-! ## As a program -/

section Prog

variable {Sl : Type} [Fintype Sl] {I : Type} {eI : BitEncoding I} {E : Type} {eE : BitEncoding E}
  (kB : BitEncoding (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))))
  (entriesP : Program I (List E) eI (listBitEncoding eE))
  (portP localP wrapP : Program (E × I) (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)))
    (prodBitEncoding eE eI) kB)

/-- **The block of the discs**, as a program: for every entry, its three keys. -/
def catDiscBlockP : Program I (List (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)))) eI (listBitEncoding kB) :=
  flatMapWithProgram entriesP (consP portP (consP localP (singleProgram wrapP)))

/-- **The key of the bijection `a_o` at an optional occurrence**, as a program: empty without one. -/
def aoKeyOptP (eS : BitEncoding Sl)
    (wkP : Program (E × I) (Option (ℕ × List (ℕ × ℕ) × ℕ)) (prodBitEncoding eE eI)
      (optionBitEncoding (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)))) :
    Program (E × I) (List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) (prodBitEncoding eE eI)
      (listBitEncoding (prodBitEncoding wKeyB (prodBitEncoding BB (prodBitEncoding NB eS)))) :=
  let a : Program ((ℕ × List (ℕ × ℕ) × ℕ) × (E × I)) (ℕ × List (ℕ × ℕ) × ℕ) _
      (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)) := projectFirst _ _
  SymPlGH.Evaluation.Odd.Record.EvenProg.optCaseE wkP
    (mapWithProgram (constant _ (listBitEncoding eS) (discSlotsL (Sl := Sl)))
      ((((natProgram 1).fanout ((inProgram ((projectFirst _ _).comp a)).fanout
        ((inProgram ((projectFirst _ _).comp ((projectSecond _ _).comp a))).fanout
          ((inProgram ((projectSecond _ _).comp ((projectSecond _ _).comp a))).fanout (natProgram 0))))).fanout
        ((constant _ BB false).fanout ((natProgram 0).fanout (entProgram _))))))
    (constant _ _ [])

theorem aoKeyOptP_run (eS : BitEncoding Sl)
    (wkP : Program (E × I) (Option (ℕ × List (ℕ × ℕ) × ℕ)) (prodBitEncoding eE eI)
      (optionBitEncoding (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB))))
    (z : E × I) : (aoKeyOptP eS wkP).run z = ((wkP.run z).map aoKey).getD [] := by
  unfold aoKeyOptP
  rw [SymPlGH.Evaluation.Odd.Record.EvenProg.optCaseE_run]
  cases wkP.run z with
  | none => simp
  | some a => simp [aoKey, discSlotsL]

variable {W A : Type} (x₀ : Sl)
  (portKey : Disc W A → List Step → List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)))
  (locVars : Term W A → List ℕ) (wrapOcc : Disc W A → List Step → Option (ℕ × List (ℕ × ℕ) × ℕ))

/-- **The program computes the block of the discs**, when the entries are the codes of the reversed pruned family and
the programs of the keys compute the keys of the coded discs. -/
theorem catDiscBlockP_run (enc : Disc W A × List Step → E) (Δ : Disc W A) (leaf : Disc W A → Bool) (x : I)
    (hent : entriesP.run x = ((discPrunedFamily leaf Δ).reverse).map enc)
    (hport : ∀ e ∈ discPrunedFamily leaf Δ, portP.run (enc e, x) = portKey e.1 e.2)
    (hloc : ∀ e ∈ discPrunedFamily leaf Δ, localP.run (enc e, x) = discLocalKey x₀ locVars e.1)
    (hwrap : ∀ e ∈ discPrunedFamily leaf Δ, wrapP.run (enc e, x) = discWrapKey wrapOcc e.1 e.2) :
    (catDiscBlockP kB entriesP portP localP wrapP).run x = catDiscBlock x₀ portKey locVars wrapOcc Δ leaf := by
  rw [catDiscBlockP, flatMapWithProgram_run, hent, List.flatMap_map, catDiscBlock]
  apply List.flatMap_congr
  intro e he
  have he' := List.mem_reverse.mp he
  simp only [consP_run, singleProgram_run, hport e he', hloc e he', hwrap e he', discKeys]

end Prog

/-! ## The largest length of a key -/

/-- **The largest length of a key** of a list of keys. -/
def catKeyBound {B : Type} (cat : List (List B)) : ℕ := (cat.map List.length).foldr max 0

theorem catLe_foldr_max : ∀ (l : List ℕ) (b : ℕ), b ∈ l → b ≤ l.foldr max 0
  | [], _, h => by simp at h
  | c :: l, b, h => by
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (catLe_foldr_max l b h) (le_max_right _ _)

theorem catKeyBound_le {B : Type} (cat : List (List B)) {k : List B} (hk : k ∈ cat) : k.length ≤ catKeyBound cat :=
  catLe_foldr_max _ _ (List.mem_map_of_mem hk)

/-- **The largest length of a key**, as a program. -/
def catKeyBoundP {B : Type} {eB : BitEncoding B} {I : Type} {eI : BitEncoding I}
    (catP : Program I (List (List B)) eI (listBitEncoding (listBitEncoding eB))) : Program I ℕ eI NB :=
  SymPlGH.Record.Direct.CoreProg.listMaxProgram (mapWithProgram catP (lengthProgram (entProgram _)))

theorem catKeyBoundP_run {B : Type} {eB : BitEncoding B} {I : Type} {eI : BitEncoding I}
    (catP : Program I (List (List B)) eI (listBitEncoding (listBitEncoding eB))) (x : I) :
    (catKeyBoundP catP).run x = catKeyBound (catP.run x) := by
  rw [catKeyBoundP, SymPlGH.Record.Direct.CoreProg.listMaxProgram_run, mapWithProgram_run, catKeyBound]
  simp

end SymPlGH.Paper.Section14Record
