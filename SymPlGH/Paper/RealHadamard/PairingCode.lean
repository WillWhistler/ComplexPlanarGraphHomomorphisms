module

public import SymPlGH.Paper.RealHadamard.Pairing
public import SymPlGH.Paper.RealHadamard.PrefixSumsCode

/-!
# The pairing of the twinned double on codes

The partner map of Section 49 on graph codes and coded colourings. A colour of the
twinned double is coded by its shore, its Hadamard index as a natural and its twin bit. If
some vertex has odd degree, the twin bit of the first such vertex is flipped. Otherwise the
coded run of the Euler reduction is replayed: at the first degree-two step whose neighbours
have different indices, every vertex whose representative is the eliminated vertex gets the
paired index.

`partnerCode_eq` identifies the coded partner map with the pairing `twinPairingOf` along the
run, for every colouring with proper shores.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-! ### Coded colourings -/

/-- A coded colour of the twinned double: shore, Hadamard index, twin bit. -/
abbrev ColourCode := Bool × ℕ × Bool

/-- The code of a colour. -/
def colourCode (x : Colour q) : ColourCode := (x.1, x.2.1.val, x.2.2)

/-- The code of a colouring of the vertices `0, …, n-1`. -/
def colouringCode {n : ℕ} (σ : Fin n → Colour q) : List ColourCode :=
  List.ofFn fun y => colourCode (σ y)

/-- Flip the twin bit of a coded colour. -/
def flipCode (x : ColourCode) : ColourCode := (x.1, x.2.1, !x.2.2)

/-- The degree of the vertex `y` in an edge list. -/
def codeDegree (edges : List (ℕ × ℕ)) (y : ℕ) : ℕ :=
  (edges.filter fun e => e.1 = y).length + (edges.filter fun e => e.2 = y).length

/-- The first vertex of odd degree, if there is one. -/
def firstOdd (n : ℕ) (edges : List (ℕ × ℕ)) : Option ℕ :=
  (List.range n).find? fun y => codeDegree edges y % 2 = 1

/-- The first vertex of odd degree of a graph code, as a vertex. -/
def firstOddFin (n : ℕ) (edges : List (ℕ × ℕ)) : Option (Fin n) :=
  (List.finRange n).find? fun y => codeDegree edges y.val % 2 = 1

/-- One factor of the two-edge product at the eliminated vertex, by its shore. -/
def twoFactor (H : Matrix (Fin q) (Fin q) ℤ) (b : Bool) (c j : Fin q) : ℤ :=
  if b = false then H c j else H j c

/-- The paired index at a failing degree-two step: `b` is the shore of the eliminated vertex,
`i` its index and `j`, `k` those of its neighbours. -/
def cpCode (H : Matrix (Fin q) (Fin q) ℤ) (b : Bool) (i j k : ℕ) : ℕ :=
  if h : i < q ∧ j < q ∧ k < q then
    (colourPairing (fun c : Fin q => twoFactor H b c ⟨j, h.2.1⟩ * twoFactor H b c ⟨k, h.2.2⟩)
      ⟨i, h.1⟩).val
  else 0

/-- Give every vertex whose representative after `pre` is `z` the index `c`. -/
def recolourCode (pre : List StepCode) (z c : ℕ) (col : List ℕ) : List ℕ :=
  col.mapIdx fun x cx => if codeRep pre x = z then c else cx

/-- The state of the coded replay: the steps read, the indices, and whether a test failed. -/
abbrev PairState := List StepCode × List ℕ × Bool

/-- One coded step of the replay. -/
def pairStep (H : Matrix (Fin q) (Fin q) ℤ) (sides : List Bool) (st : PairState)
    (s : StepCode) : PairState :=
  if st.2.2 = false ∧ s.1 = 2 ∧ st.2.1.getD s.2.2.1 0 ≠ st.2.1.getD s.2.2.2.1 0 then
    (st.1 ++ [s], recolourCode st.1 s.2.1 (cpCode H (sides.getD s.2.1 false)
      (st.2.1.getD s.2.1 0) (st.2.1.getD s.2.2.1 0) (st.2.1.getD s.2.2.2.1 0)) st.2.1, true)
  else (st.1 ++ [s], st.2.1, st.2.2)

/-- The coded cluster pairing of the indices `col` along the coded steps. -/
def codePairing (H : Matrix (Fin q) (Fin q) ℤ) (sides : List Bool) (codes : List StepCode)
    (col : List ℕ) : List ℕ :=
  (codes.foldl (pairStep H sides) ([], col, false)).2.1

/-- **The coded partner map** on a graph code `(n, edges)` and a coded colouring, along the
coded run `run n edges`. -/
def partnerCode (H : Matrix (Fin q) (Fin q) ℤ) (run : ℕ → List (ℕ × ℕ) → List StepCode)
    (x : ℕ × List (ℕ × ℕ)) (w : List ColourCode) : List ColourCode :=
  match firstOdd x.1 x.2 with
  | some v₀ => w.set v₀ (flipCode (w.getD v₀ (false, 0, false)))
  | none => w.mapIdx fun i c =>
      (c.1, (codePairing H (w.map (·.1)) (run x.1 x.2) (w.map (·.2.1))).getD i 0, c.2.2)

/-! ### List lemmas -/

theorem mapIdx_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α → β) :
    (List.ofFn f).mapIdx g = List.ofFn fun i => g i.val (f i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem set_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (x : α) :
    (List.ofFn f).set i.val x = List.ofFn (Function.update f i x) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_set, List.getElem_ofFn, Function.update_apply]
    by_cases h : i.val = j
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h).symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h']))]

theorem zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

theorem codeRep_append (pre : List StepCode) (s : StepCode) (x : ℕ) :
    codeRep (pre ++ [s]) x = relabelStep (codeRep pre x) s := by
  simp [codeRep, List.foldl_append]

theorem card_filter_get {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun e : Fin l.length => P (l.get e)).card =
      (l.filter fun x => decide (P x)).length := by
  calc (Finset.univ.filter fun e : Fin l.length => P (l.get e)).card
      = ((List.finRange l.length).filter fun e => decide (P (l.get e))).length := by
        rw [Fin.univ_def]; rfl
    _ = (((List.finRange l.length).filter fun e => decide (P (l.get e))).map l.get).length :=
        (List.length_map _).symm
    _ = (((List.finRange l.length).map l.get).filter fun x => decide (P x)).length := by
        rw [List.filter_map]; rfl
    _ = (l.filter fun x => decide (P x)).length := by rw [List.map_get_finRange]

/-! ### Degrees and the first odd vertex -/

theorem codeDegree_eq (g : GraphCode) (hg : g.Valid) (y : Fin g.vertices) :
    codeDegree g.edges y.val = degree (g.toGraph hg) y := by
  unfold codeDegree degree
  have h1 := card_filter_get g.edges fun e => e.1 = y.val
  have h2 := card_filter_get g.edges fun e => e.2 = y.val
  rw [← h1, ← h2]
  congr 1

theorem firstOdd_eq (n : ℕ) (edges : List (ℕ × ℕ)) :
    firstOdd n edges = (firstOddFin n edges).map Fin.val := by
  rw [firstOdd, firstOddFin, ← List.map_coe_finRange_eq_range, List.find?_map]
  rfl

theorem firstOddFin_some (g : GraphCode) (hg : g.Valid) {v₀ : Fin g.vertices}
    (h : firstOddFin g.vertices g.edges = some v₀) : ¬ Even (degree (g.toGraph hg) v₀) := by
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  rw [← codeDegree_eq g hg, Nat.even_iff]
  omega

theorem firstOddFin_none (g : GraphCode) (hg : g.Valid)
    (h : firstOddFin g.vertices g.edges = none) : ∀ v, Even (degree (g.toGraph hg) v) := by
  intro v
  have hp := List.find?_eq_none.mp h v (List.mem_finRange v)
  simp only [decide_eq_true_eq] at hp
  rw [← codeDegree_eq g hg, Nat.even_iff]
  omega

/-! ### The coded replay is the cluster pairing -/

theorem foldl_pairStep_done (sides : List Bool) :
    ∀ (codes : List StepCode) (st : PairState), st.2.2 = true →
      (codes.foldl (pairStep H sides) st).2.1 = st.2.1 := by
  intro codes
  induction codes with
  | nil => intro st _; rfl
  | cons s codes ih =>
    intro st hst
    rw [List.foldl_cons, ih _ (by unfold pairStep; split_ifs with h <;> simp_all)]
    unfold pairStep
    split_ifs with h
    · simp_all
    · rfl

theorem cpCode_eq {n : ℕ} (side : Fin n → Bool) (a : Fin n → Fin q) {z u v : Fin n}
    (hu : u ≠ z) (hv : v ≠ z) :
    cpCode H (side z) (a z).val (a u).val (a v).val =
      (colourPairing (pairValues H side z u v a) (a z)).val := by
  unfold cpCode
  rw [dite_eq_left ⟨(a z).2, (a u).2, (a v).2⟩]
  congr 2
  funext c
  simp only [pairValues, pairFactor, sidedFactor, twoFactor, Function.update_self,
    Function.update_of_ne hu, Function.update_of_ne hv]

theorem foldl_pairStep_eq {n m : ℕ} {G : MultiGraph (Fin n) (Fin m)} (side : Fin n → Bool) :
    ∀ (ss : List (EulerStep (Fin n) (Fin m))) (S : FlatState (Fin n) (Fin m))
      (pre : List StepCode) (a : Fin n → Fin q), FlatState.LegalRun G S ss →
      (∀ x : Fin n, (S.rep x).val = codeRep pre x.val) →
      ((ss.map EulerStep.code).foldl (pairStep H (List.ofFn side))
          (pre, List.ofFn (fun y => (a y).val), false)).2.1 =
        List.ofFn fun y => (flatPairing H side S ss a y).val := by
  intro ss
  induction ss with
  | nil => intro S pre a _ _; rfl
  | cons s ss ih =>
    intro S pre a hL hrep
    cases s with
    | parallel e f =>
      have hstep : pairStep H (List.ofFn side) (pre, List.ofFn (fun y => (a y).val), false)
          ((EulerStep.parallel e f : EulerStep (Fin n) (Fin m)).code) =
          (pre ++ [(EulerStep.parallel e f : EulerStep (Fin n) (Fin m)).code],
            List.ofFn (fun y => (a y).val), false) := by
        simp [pairStep, EulerStep.code]
      rw [List.map_cons, List.foldl_cons, hstep]
      exact ih _ _ a hL.2 fun x => by
        rw [codeRep_append, ← hrep]
        simp [relabelStep, EulerStep.code, FlatState.next]
    | isolated z =>
      have hstep : pairStep H (List.ofFn side) (pre, List.ofFn (fun y => (a y).val), false)
          ((EulerStep.isolated z : EulerStep (Fin n) (Fin m)).code) =
          (pre ++ [(EulerStep.isolated z : EulerStep (Fin n) (Fin m)).code],
            List.ofFn (fun y => (a y).val), false) := by
        simp [pairStep, EulerStep.code]
      rw [List.map_cons, List.foldl_cons, hstep]
      exact ih _ _ a hL.2 fun x => by
        rw [codeRep_append, ← hrep]
        simp [relabelStep, EulerStep.code, FlatState.next]
    | degreeTwo z u v e₁ e₂ =>
      obtain ⟨_, _, _, _, _, _, _, _, hu, hv, _⟩ := hL.1
      have hgu : (List.ofFn fun y => (a y).val).getD u.val 0 = (a u).val := getD_ofFn_val _ _ _
      have hgv : (List.ofFn fun y => (a y).val).getD v.val 0 = (a v).val := getD_ofFn_val _ _ _
      have hgz : (List.ofFn fun y => (a y).val).getD z.val 0 = (a z).val := getD_ofFn_val _ _ _
      have hsz : (List.ofFn side).getD z.val false = side z := getD_ofFn_val _ _ _
      rw [List.map_cons, List.foldl_cons]
      by_cases hauv : a u = a v
      · have hstep : pairStep H (List.ofFn side) (pre, List.ofFn (fun y => (a y).val), false)
            ((EulerStep.degreeTwo z u v e₁ e₂ : EulerStep (Fin n) (Fin m)).code) =
            (pre ++ [(EulerStep.degreeTwo z u v e₁ e₂ : EulerStep (Fin n) (Fin m)).code],
              List.ofFn (fun y => (a y).val), false) := by
          unfold pairStep
          rw [ite_eq_right]
          simp only [EulerStep.code, hgu, hgv, hauv]
          simp
        rw [hstep, show flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) a =
          flatPairing H side (S.next (.degreeTwo z u v e₁ e₂)) ss a from ite_eq_left hauv]
        exact ih _ _ a hL.2 fun x => by
          rw [codeRep_append, ← hrep]
          simp only [relabelStep, EulerStep.code, FlatState.next, true_and]
          by_cases h : S.rep x = v
          · rw [ite_eq_left h, ite_eq_left (by rw [h])]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'))]
      · have hne : (a u).val ≠ (a v).val := fun h => hauv (Fin.ext h)
        have hstep : pairStep H (List.ofFn side) (pre, List.ofFn (fun y => (a y).val), false)
            ((EulerStep.degreeTwo z u v e₁ e₂ : EulerStep (Fin n) (Fin m)).code) =
            (pre ++ [(EulerStep.degreeTwo z u v e₁ e₂ : EulerStep (Fin n) (Fin m)).code],
              recolourCode pre z.val (cpCode H (side z) (a z).val (a u).val (a v).val)
                (List.ofFn (fun y => (a y).val)), true) := by
          unfold pairStep
          rw [ite_eq_left]
          · simp only [EulerStep.code, hgu, hgv, hgz, hsz]
          · simp [EulerStep.code, hne]
        rw [hstep, foldl_pairStep_done _ _ _ rfl,
          show flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) a =
            recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a from
          ite_eq_right hauv, cpCode_eq side a hu hv, recolourCode, mapIdx_ofFn]
        dsimp only
        congr 1
        funext y
        simp only [recolourCluster, ← hrep]
        by_cases h : S.rep y = z
        · rw [ite_eq_left (by rw [h]), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]

theorem codePairing_eq {n m : ℕ} {G : MultiGraph (Fin n) (Fin m)} (side : Fin n → Bool)
    {ss : List (EulerStep (Fin n) (Fin m))} (hL : FlatState.LegalRun G FlatState.initial ss)
    (a : Fin n → Fin q) :
    codePairing H (List.ofFn side) (ss.map EulerStep.code) (List.ofFn fun y => (a y).val) =
      List.ofFn fun y => (flatPairing H side FlatState.initial ss a y).val :=
  foldl_pairStep_eq side ss _ [] a hL fun _ => rfl

/-- **The coded partner map is the twin pairing along the run.** For a graph code whose coded
run is the code of a legal list of steps, and a colouring with proper shores, the coded
partner of the coded colouring is the code of its partner under `twinPairingOf`. -/
theorem partnerCode_eq {run : ℕ → List (ℕ × ℕ) → List StepCode} (g : GraphCode) (hg : g.Valid)
    {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}
    (hcode : run g.vertices g.edges = ss.map EulerStep.code)
    (hL : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
    (σ : Fin g.vertices → Colour q) (hσ : (g.toGraph hg).ProperSide (shores σ)) :
    partnerCode H run (g.vertices, g.edges) (colouringCode σ) =
      colouringCode (twinPairingOf (g.toGraph hg)
        (fun s => flatPairing H s FlatState.initial ss) (firstOddFin g.vertices g.edges) σ) := by
  unfold partnerCode
  rw [firstOdd_eq]
  cases h : firstOddFin g.vertices g.edges with
  | some v₀ =>
    simp only [Option.map_some]
    rw [colouringCode, getD_ofFn_val, set_ofFn]
    unfold colouringCode twinPairingOf
    congr 1
    funext y
    by_cases hy : y = v₀
    · subst hy; simp [colourCode, flipCode, flipBit]
    · simp [Function.update_of_ne hy]
  | none =>
    simp only [Option.map_none]
    have hs : (colouringCode σ).map (·.1) = List.ofFn (shores σ) := by
      simp only [colouringCode, List.map_ofFn, colourCode, Function.comp_def]; rfl
    have hc : (colouringCode σ).map (·.2.1) = List.ofFn fun y => (indices σ y).val := by
      simp only [colouringCode, List.map_ofFn, colourCode, Function.comp_def]; rfl
    rw [hs, hc, hcode, codePairing_eq _ hL]
    conv_lhs => rw [colouringCode, mapIdx_ofFn]
    unfold colouringCode twinPairingOf
    congr 1
    funext y
    rw [getD_ofFn_val]
    simp only [colourCode, ite_eq_left hσ]

end SymPlGH.Paper.RealHadamard
