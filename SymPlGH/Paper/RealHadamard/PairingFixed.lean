module

public import SymPlGH.Paper.RealHadamard.PairingRank
public import SymPlGH.Paper.ListFacts

/-!
# Ranking the fixed points of the pairing

The nonzero fixed points of the pairing of the twinned double, coded as lists, are ranked in
mixed radix: first the twin bits, then the shore of the root of every shore class, then the
index of every retired cluster, read at the isolated and degree-two steps of the run.
`unrankCode` inverts `rankCode` on the fixed points (`unrankCode_rankCode`) and every number
below the product of the radices is the rank of a fixed point (`exists_unrankCode`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-! ### Shore classes on codes -/

/-- The class and parity of a coded vertex, `(0, false)` off the list. -/
def labelAt (lab : List (ℕ × Bool)) (w : ℕ) : ℕ × Bool := lab.getD w (0, false)

/-- One edge joins the shore classes of its endpoints, on codes. -/
def shoreStepC (st : List (ℕ × Bool)) (e : ℕ × ℕ) : List (ℕ × Bool) :=
  if (labelAt st e.1).1 = (labelAt st e.2).1 then st
  else st.map fun l => if l.1 = (labelAt st e.2).1 then
    ((labelAt st e.1).1, xor l.2 (xor (labelAt st e.2).2 (xor (labelAt st e.1).2 true))) else l

/-- The shore classes of a graph code. -/
def shoreLabelsCode (n : ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  edges.foldl shoreStepC ((List.range n).map fun x => (x, false))

/-- The code of a labelling of the vertices. -/
def codeL {n : ℕ} (L : Fin n → Fin n × Bool) : List (ℕ × Bool) :=
  List.ofFn fun w => ((L w).1.val, (L w).2)

theorem labelAt_codeL {n : ℕ} (L : Fin n → Fin n × Bool) (w : Fin n) :
    labelAt (codeL L) w.val = ((L w).1.val, (L w).2) := getD_ofFn_val _ _ _

theorem shoreStepC_codeL {n : ℕ} (L : Fin n → Fin n × Bool) (p : Fin n × Fin n) :
    shoreStepC (codeL L) (p.1.val, p.2.val) = codeL (shoreStepF L p) := by
  unfold shoreStepC shoreStepF
  simp only [labelAt_codeL]
  by_cases h : (L p.1).1 = (L p.2).1
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]
    unfold codeL
    rw [List.map_ofFn]
    congr 1
    funext w
    simp only [Function.comp]
    by_cases hw : (L w).1 = (L p.2).1
    · rw [ite_eq_left (by rw [hw]), ite_eq_left hw]
    · rw [ite_eq_right (fun h' => hw (Fin.ext h')), ite_eq_right hw]

/-- The edges of a graph code as pairs of vertices. -/
def edgePairs (g : GraphCode) (hg : g.Valid) : List (Fin g.vertices × Fin g.vertices) :=
  List.ofFn fun e => ((g.toGraph hg).src e, (g.toGraph hg).dst e)

theorem edges_eq_edgePairs (g : GraphCode) (hg : g.Valid) :
    g.edges = (edgePairs g hg).map fun p => (p.1.val, p.2.val) := by
  rw [edgePairs, List.map_ofFn]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [GraphCode.toGraph]

theorem shoreLabelsCode_eq (g : GraphCode) (hg : g.Valid) :
    shoreLabelsCode g.vertices g.edges = codeL (shoreClasses (edgePairs g hg)) := by
  have hinit : (List.range g.vertices).map (fun x => (x, false)) =
      codeL (fun w : Fin g.vertices => (w, false)) := by
    apply List.ext_getElem
    · simp [codeL]
    · intro i h₁ h₂
      simp [codeL]
  rw [shoreLabelsCode, hinit, shoreClasses]
  conv_lhs => rw [edges_eq_edgePairs g hg]
  rw [List.foldl_map]
  generalize (fun w : Fin g.vertices => (w, false)) = L₀
  induction edgePairs g hg generalizing L₀ with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, List.foldl_cons, shoreStepC_codeL, ih]

theorem properSide_iff_edgePairs (g : GraphCode) (hg : g.Valid) (s : Fin g.vertices → Bool) :
    (g.toGraph hg).ProperSide s ↔ ∀ p ∈ edgePairs g hg, s p.1 ≠ s p.2 := by
  constructor
  · intro h p hp
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp
    exact h e
  · intro h e
    exact h _ (List.mem_ofFn.mpr ⟨e, rfl⟩)

/-! ### Ranks -/

/-- The radices of the digits of a fixed point: a twin bit per vertex, a shore bit per root of
a shore class, an index per isolated or degree-two step. -/
def rankRadices (q n : ℕ) (lab : List (ℕ × Bool)) (codes : List StepCode) : List ℕ :=
  List.replicate n 2 ++ (List.range n).map (fun w => if (labelAt lab w).1 = w then 2 else 1) ++
    codes.map (colourRadix q)

/-- The digits of a coded colouring. -/
def rankDigits (n : ℕ) (lab : List (ℕ × Bool)) (codes : List StepCode) (w : List ColourCode) :
    List ℕ :=
  (w.map fun c => if c.2.2 then 1 else 0) ++
    (List.range n).map (fun i => if (labelAt lab i).1 = i then
      (if (w.getD i (false, 0, false)).1 then 1 else 0) else 0) ++
    codes.map fun s => colourDigit s (w.map (·.2.1))

/-- **The rank of a coded colouring** on the graph code `x`, along the coded run `run`. -/
def rankCode (q : ℕ) (run : ℕ → List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ))
    (w : List ColourCode) : ℕ :=
  mixedValue ((rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x.1 x.2)).zip
    (rankDigits x.1 (shoreLabelsCode x.1 x.2) (run x.1 x.2) w))

/-- The coded colouring from its digits. -/
def unrankDigits (n : ℕ) (lab : List (ℕ × Bool)) (codes : List StepCode) (ds : List ℕ) :
    List ColourCode :=
  (List.range n).map fun w =>
    (xor (decide (((ds.drop n).take n).getD (labelAt lab w).1 0 = 1)) (labelAt lab w).2,
      (colourRecon codes (ds.drop (n + n)) (List.replicate n 0)).getD w 0,
      decide ((ds.take n).getD w 0 = 1))

/-- **The coded fixed point of a rank** on the graph code `x`. -/
def unrankCode (q : ℕ) (run : ℕ → List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ))
    (N : ℕ) : List ColourCode :=
  unrankDigits x.1 (shoreLabelsCode x.1 x.2) (run x.1 x.2)
    (mixedDecode (rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x.1 x.2)) N)

/-! ### List plumbing -/

theorem length_rankRadices (q n : ℕ) (lab : List (ℕ × Bool)) (codes : List StepCode) :
    (rankRadices q n lab codes).length = n + n + codes.length := by
  simp [rankRadices]; omega

theorem length_rankDigits (n : ℕ) (lab : List (ℕ × Bool)) (codes : List StepCode)
    (w : List ColourCode) (hw : w.length = n) :
    (rankDigits n lab codes w).length = n + n + codes.length := by
  simp [rankDigits, hw]; omega

theorem mem_zip_getElem {α β : Type} (l₁ : List α) (l₂ : List β) {i : ℕ} (h₁ : i < l₁.length)
    (h₂ : i < l₂.length) : (l₁[i], l₂[i]) ∈ l₁.zip l₂ := by
  have h : i < (l₁.zip l₂).length := by simp [h₁, h₂]
  have := List.getElem_mem h
  simpa using this

theorem getD_lt_of_zip {l₁ l₂ : List ℕ} (h : ∀ p ∈ l₁.zip l₂, p.2 < p.1) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₂.getD i 0 < l₁[i] := by
  rw [List.getD_eq_getElem _ _ h₂]
  exact h _ (mem_zip_getElem l₁ l₂ h₁ h₂)

theorem eq_of_lt_two {d : ℕ} (h : d < 2) : (if decide (d = 1) then 1 else 0) = d := by
  interval_cases d <;> rfl

theorem colourCode_injective : Function.Injective (colourCode (q := q)) := by
  intro x y h
  simp only [colourCode, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (Fin.ext h.2.1) h.2.2)

theorem colouringCode_injective {n : ℕ} : Function.Injective (colouringCode (q := q) (n := n)) := by
  intro σ τ h
  have h' := List.ofFn_inj.mp h
  funext y
  exact colourCode_injective (congrFun h' y)

section Fixed

variable (g : GraphCode) (hg : g.Valid)
include hg

/-- The shore classes of the graph code. -/
abbrev classesOf : Fin g.vertices → Fin g.vertices × Bool := shoreClasses (edgePairs g hg)

theorem rankDigits_eq (codes : List StepCode) (σ : Fin g.vertices → Colour q) :
    rankDigits g.vertices (shoreLabelsCode g.vertices g.edges) codes (colouringCode σ) =
      List.ofFn (fun y => if (σ y).2.2 then 1 else 0) ++
        List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0) else 0) ++
        codes.map fun s => colourDigit s (List.ofFn fun y => (σ y).2.1.val) := by
  unfold rankDigits
  rw [shoreLabelsCode_eq g hg, range_map_eq_ofFn]
  congr 2
  · simp only [colouringCode, List.map_ofFn]; rfl
  · congr 1
    funext y
    rw [labelAt_codeL]
    simp only [colouringCode, getD_ofFn_val, colourCode]
    by_cases h : (classesOf g hg y).1 = y
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]
  · simp only [colouringCode, List.map_ofFn]; rfl

theorem rankRadices_eq (codes : List StepCode) :
    rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges) codes =
      List.ofFn (fun _ : Fin g.vertices => 2) ++
        List.ofFn (fun y => if (classesOf g hg y).1 = y then 2 else 1) ++
        codes.map (colourRadix q) := by
  unfold rankRadices
  rw [shoreLabelsCode_eq g hg, range_map_eq_ofFn, List.ofFn_const]
  congr 2
  congr 1
  funext y
  rw [labelAt_codeL]
  by_cases h : (classesOf g hg y).1 = y
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]

variable {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}

omit hg in
theorem colourDigit_lt (σ : Fin g.vertices → Colour q)
    (s : EulerStep (Fin g.vertices) (Fin g.edges.length)) :
    colourDigit (EulerStep.code s) (List.ofFn fun y => (σ y).2.1.val) <
      colourRadix q (EulerStep.code s) := by
  cases s with
  | parallel e f => simp [colourDigit, colourRadix, EulerStep.code]
  | isolated z => simp [colourDigit, colourRadix, EulerStep.code]
  | degreeTwo z u v e₁ e₂ => simp [colourDigit, colourRadix, EulerStep.code]

/-- The digits of every coded colouring lie below their radices. -/
theorem rankDigits_valid (σ : Fin g.vertices → Colour q) :
    ∀ p ∈ (rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
        (ss.map EulerStep.code)).zip
      (rankDigits g.vertices (shoreLabelsCode g.vertices g.edges) (ss.map EulerStep.code)
        (colouringCode σ)), p.2 < p.1 := by
  rw [rankRadices_eq g hg, rankDigits_eq g hg, List.zip_append (by simp),
    List.zip_append (by simp), zip_ofFn, zip_ofFn, List.zip_map']
  intro p hp
  simp only [List.mem_append, List.mem_ofFn] at hp
  rcases hp with (⟨y, rfl⟩ | ⟨y, rfl⟩) | hp
  · simp only; split_ifs <;> norm_num
  · simp only; split_ifs <;> norm_num
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    exact colourDigit_lt g σ s

theorem decode_rank (σ : Fin g.vertices → Colour q) :
    mixedDecode (rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
        (ss.map EulerStep.code))
      (mixedValue ((rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
        (ss.map EulerStep.code)).zip
        (rankDigits g.vertices (shoreLabelsCode g.vertices g.edges) (ss.map EulerStep.code)
          (colouringCode σ)))) =
      rankDigits g.vertices (shoreLabelsCode g.vertices g.edges) (ss.map EulerStep.code)
        (colouringCode σ) := by
  have hlen : (rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
      (ss.map EulerStep.code)).length = (rankDigits g.vertices (shoreLabelsCode g.vertices g.edges)
        (ss.map EulerStep.code) (colouringCode σ)).length := by
    rw [length_rankRadices, length_rankDigits _ _ _ _ (by simp [colouringCode])]
  have h := mixedDecode_value _ (rankDigits_valid g hg (ss := ss) σ)
  rw [List.map_fst_zip (le_of_eq hlen), List.map_snd_zip (le_of_eq hlen.symm)] at h
  exact h

/-- **Unranking inverts ranking on the fixed points.** For a legal run emptying the graph and a
colouring with proper shores passing every test, decoding the rank gives the colouring back. -/
theorem unrankCode_rankCode {run : ℕ → List (ℕ × ℕ) → List StepCode}
    (hcode : run g.vertices g.edges = ss.map EulerStep.code)
    (hL : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState _ _).alive = ∅)
    (σ : Fin g.vertices → Colour q) (hσ : (g.toGraph hg).ProperSide (shores σ))
    (hP : AllPass FlatState.initial ss (indices σ)) :
    unrankCode q run (g.vertices, g.edges) (rankCode q run (g.vertices, g.edges) (colouringCode σ))
        =
      colouringCode σ := by
  unfold unrankCode rankCode
  simp only
  rw [hcode, decode_rank g hg σ, rankDigits_eq g hg]
  unfold unrankDigits
  have hD1 : ((List.ofFn (fun y => if (σ y).2.2 then 1 else 0) ++
      List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0) else 0) ++
      (ss.map EulerStep.code).map fun s => colourDigit s (List.ofFn fun y => (σ y).2.1.val)).take
        g.vertices) = List.ofFn (fun y => if (σ y).2.2 then 1 else 0) := by
    rw [List.append_assoc, List.take_left' (by simp)]
  have hD2 : ((List.ofFn (fun y => if (σ y).2.2 then 1 else 0) ++
      List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0) else 0) ++
      (ss.map EulerStep.code).map fun s => colourDigit s (List.ofFn fun y => (σ y).2.1.val)).drop
        g.vertices).take g.vertices =
      List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0) else 0) := by
    rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  have hD3 : (List.ofFn (fun y => if (σ y).2.2 then 1 else 0) ++
      List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0) else 0) ++
      (ss.map EulerStep.code).map fun s => colourDigit s (List.ofFn fun y => (σ y).2.1.val)).drop
        (g.vertices + g.vertices) =
      (ss.map EulerStep.code).map fun s => colourDigit s (List.ofFn fun y => (σ y).2.1.val) := by
    rw [List.drop_left' (by simp)]
  rw [hD1, hD2, hD3, shoreLabelsCode_eq g hg, range_map_eq_ofFn]
  unfold colouringCode
  congr 1
  funext y
  have hinv := shoreClasses_inv (edgePairs g hg)
  have hroot : classesOf g hg (classesOf g hg y).1 = ((classesOf g hg y).1, false) :=
    hinv.root y
  have hspec := (shoreClasses_spec (edgePairs g hg) ⟨shores σ,
    (properSide_iff_edgePairs g hg _).mp hσ⟩).2.2 (shores σ)
    ((properSide_iff_edgePairs g hg _).mp hσ)
  have hside := congrFun hspec y
  have hrec := colourRecon_eq ss _ hL hempty (indices σ) (List.replicate g.vertices 0) (by simp) hP
    y (Finset.mem_univ y)
  rw [labelAt_codeL, getD_ofFn_val, getD_ofFn_val]
  simp only [colourCode]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    rw [ite_eq_left (show (classesOf g hg (classesOf g hg y).1).1 = (classesOf g hg y).1 by
      rw [hroot])]
    unfold shoreOf at hside
    have hb : decide ((if (σ (classesOf g hg y).1).1 = true then 1 else 0) = 1) =
        (σ (classesOf g hg y).1).1 := by
      cases (σ (classesOf g hg y).1).1 <;> rfl
    rw [hb]
    exact hside
  · exact hrec
  · simp only
    cases (σ y).2.2 <;> simp

/-- **Every number below the product of the radices is the rank of a fixed point.** -/
theorem exists_unrankCode {run : ℕ → List (ℕ × ℕ) → List StepCode}
    (hcode : run g.vertices g.edges = ss.map EulerStep.code)
    (hL : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss)
    (hempty : (FlatState.initial.run ss : FlatState _ _).alive = ∅)
    (hbip : ∃ s, (g.toGraph hg).ProperSide s) {N : ℕ}
    (hN : N < (rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
      (ss.map EulerStep.code)).prod) :
    ∃ σ : Fin g.vertices → Colour q, (g.toGraph hg).ProperSide (shores σ) ∧
      AllPass FlatState.initial ss (indices σ) ∧
      unrankCode q run (g.vertices, g.edges) N = colouringCode σ ∧
      rankCode q run (g.vertices, g.edges) (colouringCode σ) = N := by
  set R := rankRadices q g.vertices (shoreLabelsCode g.vertices g.edges)
      (ss.map EulerStep.code) with hR
  set ds := mixedDecode R N with hds
  obtain ⟨hval, hvalid⟩ := mixedValue_decode R N hN
  have hlen : ds.length = g.vertices + g.vertices + (ss.map EulerStep.code).length := by
    rw [hds, length_mixedDecode, hR, length_rankRadices]
  set D1 := ds.take g.vertices with hD1
  set D2 := (ds.drop g.vertices).take g.vertices with hD2
  set D3 := ds.drop (g.vertices + g.vertices) with hD3
  have hsplit : ds = D1 ++ D2 ++ D3 := by
    rw [hD1, hD2, hD3, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  have hl1 : D1.length = g.vertices := by rw [hD1, List.length_take]; omega
  have hl2 : D2.length = g.vertices := by rw [hD2, List.length_take, List.length_drop]; omega
  have hl3 : D3.length = ss.length := by rw [hD3, List.length_drop, hlen]; simp
  have hRs : R = List.ofFn (fun _ : Fin g.vertices => 2) ++
      List.ofFn (fun y => if (classesOf g hg y).1 = y then 2 else 1) ++
      (ss.map EulerStep.code).map (colourRadix q) := rankRadices_eq g hg _
  have hzip : R.zip ds = ((List.ofFn (fun _ : Fin g.vertices => 2)).zip D1 ++
      (List.ofFn (fun y => if (classesOf g hg y).1 = y then 2 else 1)).zip D2) ++
      ((ss.map EulerStep.code).map (colourRadix q)).zip D3 := by
    rw [hRs, hsplit, List.zip_append (by simp [hl1, hl2]), List.zip_append (by simp [hl1])]
  have hv : ∀ p ∈ R.zip ds, p.2 < p.1 := hvalid
  rw [hzip] at hv
  have hv1 : ∀ y : Fin g.vertices, D1.getD y.val 0 < 2 := fun y => by
    have := getD_lt_of_zip (i := y.val)
      (fun p hp => hv p (List.mem_append_left _ (List.mem_append_left _ hp)))
      (by simp) (by rw [hl1]; exact y.2)
    simpa using this
  have hv2 : ∀ y : Fin g.vertices, D2.getD y.val 0 <
      if (classesOf g hg y).1 = y then 2 else 1 := fun y => by
    have := getD_lt_of_zip (i := y.val)
      (fun p hp => hv p (List.mem_append_left _ (List.mem_append_right _ hp)))
      (by simp) (by rw [hl2]; exact y.2)
    simpa using this
  have hv3 : ∀ p ∈ (ss.map EulerStep.code).zip D3, p.2 < colourRadix q p.1 := by
    intro p hp
    have := hv (colourRadix q p.1, p.2) (List.mem_append_right _ (by
      rw [List.zip_map_left, List.mem_map]
      exact ⟨p, hp, rfl⟩))
    exact this
  obtain ⟨_, hlt, hspec⟩ := colourRecon_spec ss _ hL hempty D3 hl3 hv3
    (List.replicate g.vertices 0) (by simp)
  set rec := colourRecon (ss.map EulerStep.code) D3 (List.replicate g.vertices 0) with hrec
  let a : Fin g.vertices → Fin q := fun y => ⟨rec.getD y.val 0, hlt y (Finset.mem_univ y)⟩
  obtain ⟨hP, hdig⟩ := hspec a fun y _ => rfl
  let t : Fin g.vertices → Bool := fun r => decide (D2.getD r.val 0 = 1)
  obtain ⟨s₀, hs₀⟩ := hbip
  have hcl := shoreClasses_spec (edgePairs g hg) ⟨s₀, (properSide_iff_edgePairs g hg _).mp hs₀⟩
  let σ : Fin g.vertices → Colour q := fun y =>
    (shoreOf (classesOf g hg) t y, a y, decide (D1.getD y.val 0 = 1))
  have hσs : shores σ = shoreOf (classesOf g hg) t := rfl
  have hσi : indices σ = a := rfl
  refine ⟨σ, ?_, by rw [hσi]; exact hP, ?_, ?_⟩
  · rw [hσs, properSide_iff_edgePairs]
    exact hcl.1 t
  · unfold unrankCode unrankDigits
    simp only
    rw [hcode, ← hR, ← hds, ← hD1, ← hD2, ← hD3, ← hrec, shoreLabelsCode_eq g hg, range_map_eq_ofFn]
    unfold colouringCode
    congr 1
    funext y
    rw [labelAt_codeL]
    rfl
  · unfold rankCode
    simp only
    have hdig' : (ss.map EulerStep.code).map (fun s => colourDigit s
        (List.ofFn fun y => (σ y).2.1.val)) = D3 := hdig
    rw [hcode, ← hR, rankDigits_eq g hg, hdig']
    have e1 : List.ofFn (fun y => if (σ y).2.2 then 1 else 0) = D1 := by
      apply List.ext_getElem (by simp [hl1])
      intro i h₁ h₂
      have := hv1 ⟨i, by simpa using h₁⟩
      rw [List.getD_eq_getElem _ _ h₂] at this
      simp only [List.getElem_ofFn, σ, List.getD_eq_getElem _ _ h₂]
      exact eq_of_lt_two this
    have e2 : List.ofFn (fun y => if (classesOf g hg y).1 = y then (if (σ y).1 then 1 else 0)
        else 0) = D2 := by
      apply List.ext_getElem (by simp [hl2])
      intro i h₁ h₂
      have hi : i < g.vertices := by simpa using h₁
      have := hv2 ⟨i, hi⟩
      rw [List.getD_eq_getElem _ _ h₂] at this
      simp only [List.getElem_ofFn]
      by_cases hr : (classesOf g hg ⟨i, hi⟩).1 = ⟨i, hi⟩
      · rw [ite_eq_left hr] at this ⊢
        have ht := hcl.2.1 t ⟨i, hi⟩ hr
        simp only [σ, ht, t, List.getD_eq_getElem _ _ h₂]
        exact eq_of_lt_two this
      · rw [ite_eq_right hr] at this ⊢
        omega
    rw [e1, e2, ← hsplit]
    exact hval

end Fixed

end SymPlGH.Paper.RealHadamard
