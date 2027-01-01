module

public import SymPlGH.Paper.RealHadamard.PairingCode

/-!
# The fixed points of the pairing in mixed radix

A colouring passing every test of the run is fixed by the pairing. Its fixed points are
coded by digits: one twin bit per vertex, one shore bit per class of the shore relation, and
one index per isolated or degree-two step, the index of the cluster retired there (Section 49: there is one
independently chosen colour for each retired cluster).

* `AllPass` records the tests; `flatPairing_eq_self_iff` says that the fixed points are the
  colourings passing every test.
* `colourRecon` reads the steps backwards and gives every vertex the index of the cluster in
  which it is retired: a vertex identified with `u` takes the index of `u`.
  `colourRecon_eq` and `colourRecon_spec` show that this inverts the reading of the indices.
* `shoreLabels` joins the shore classes along the edges, with the parity of each vertex with
  respect to the root of its class. The proper shore assignments are the free choices at the
  roots (`shoreLabels_spec`).
* `mixedValue` and `mixedDecode` are the mixed radix maps.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-! ### The tests of a run -/

section Pass

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Every degree-two test of the steps passes: the two neighbours have equal indices. -/
def AllPass : FlatState V E → List (EulerStep V E) → (V → Fin q) → Prop
  | _, [], _ => True
  | S, .degreeTwo z u v e₁ e₂ :: ss, a =>
      a u = a v ∧ AllPass (S.next (.degreeTwo z u v e₁ e₂)) ss a
  | S, s :: ss, a => AllPass (S.next s) ss a

variable [Fintype E] {G : MultiGraph V E} {side : V → Bool}

/-- **The fixed points of the cluster pairing are the colourings passing every test.** -/
theorem flatPairing_eq_self_iff (hH : IsRealHadamard H) :
    ∀ (ss : List (EulerStep V E)) (S : FlatState V E), FlatInv G side S →
      FlatState.LegalRun G S ss → (S.run ss).alive = ∅ → ∀ a, Monochrome S a →
      (flatPairing H side S ss a = a ↔ AllPass S ss a) := by
  intro ss
  induction ss with
  | nil => intro S _ _ _ a _; exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons s ss ih =>
    intro S hI hL hS a ha
    have hI' := hI.next hL.1
    cases s with
    | parallel e f => exact ih _ hI' hL.2 hS a ha
    | isolated z => exact ih _ hI' hL.2 hS a ha
    | degreeTwo z u v e₁ e₂ =>
      by_cases hauv : a u = a v
      · have hF : flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) a =
            flatPairing H side (S.next (.degreeTwo z u v e₁ e₂)) ss a := ite_eq_left hauv
        have h := ih _ hI' hL.2 hS a (monochrome_next_degreeTwo hI hL.1 ha hauv)
        rw [hF]
        exact ⟨fun h' => ⟨hauv, h.mp h'⟩, fun h' => h.mpr h'.2⟩
      · have hF : flatPairing H side S (.degreeTwo z u v e₁ e₂ :: ss) a =
            recolourCluster S z (colourPairing (pairValues H side z u v a) (a z)) a :=
          ite_eq_right hauv
        rw [hF]
        exact ⟨fun h => absurd h (pairingProps_degreeTwo_ne (H := H) hH hI hL.1 ha hauv).2.2.2.1,
          fun h => absurd h.1 hauv⟩

omit [Fintype E] in
theorem FlatState.alive_next_subset {S : FlatState V E} (s : EulerStep V E) :
    (S.next s).alive ⊆ S.alive := by
  cases s with
  | parallel e f => exact fun _ h => h
  | isolated z => exact Finset.erase_subset _ _
  | degreeTwo z u v e₁ e₂ =>
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

omit [Fintype E] in
theorem allPass_congr :
    ∀ (ss : List (EulerStep V E)) (S : FlatState V E), FlatState.LegalRun G S ss →
      ∀ a b : V → Fin q, (∀ y ∈ S.alive, a y = b y) → (AllPass S ss a ↔ AllPass S ss b) := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ _; exact Iff.rfl
  | cons s ss ih =>
    intro S hL a b hab
    have hab' : ∀ y ∈ (S.next s).alive, a y = b y := fun y hy =>
      hab y (FlatState.alive_next_subset s hy)
    cases s with
    | parallel e f => exact ih _ hL.2 a b hab'
    | isolated z => exact ih _ hL.2 a b hab'
    | degreeTwo z u v e₁ e₂ =>
      obtain ⟨_, huA, hvA, _⟩ := hL.1
      change (a u = a v ∧ _) ↔ (b u = b v ∧ _)
      rw [hab u huA, hab v hvA, ih _ hL.2 a b hab']

end Pass

/-! ### List lemmas -/

theorem getD_set_self {α : Type} (l : List α) {i : ℕ} (h : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne {α : Type} (l : List α) {i j : ℕ} (h : i ≠ j) (x d : α) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ### The indices of the retired clusters -/

/-- The index read at a coded step: that of the eliminated vertex, `0` at a parallel pair. -/
def colourDigit (s : StepCode) (col : List ℕ) : ℕ := if s.1 = 0 then 0 else col.getD s.2.1 0

/-- The number of index choices at a coded step: `q` at an isolated or degree-two step. -/
def colourRadix (q : ℕ) (s : StepCode) : ℕ := if s.1 = 0 then 1 else q

/-- One coded step read backwards: the eliminated vertex gets its digit, and at a degree-two
step the identified vertex `v` gets the index of `u`. -/
def reconStep (p : StepCode × ℕ) (acc : List ℕ) : List ℕ :=
  if p.1.1 = 1 then acc.set p.1.2.1 p.2
  else if p.1.1 = 2 then (acc.set p.1.2.2.2.1 (acc.getD p.1.2.2.1 0)).set p.1.2.1 p.2
  else acc

/-- The indices of all vertices from the digits of the coded steps, read backwards. -/
def colourRecon (codes : List StepCode) (cds : List ℕ) (init : List ℕ) : List ℕ :=
  (codes.zip cds).foldr reconStep init

theorem colourRecon_cons (c : StepCode) (cs : List StepCode) (d : ℕ) (ds : List ℕ)
    (init : List ℕ) :
    colourRecon (c :: cs) (d :: ds) init = reconStep (c, d) (colourRecon cs ds init) := rfl

theorem length_reconStep (p : StepCode × ℕ) (acc : List ℕ) :
    (reconStep p acc).length = acc.length := by
  unfold reconStep
  split_ifs <;> simp

theorem length_colourRecon (codes : List StepCode) (cds : List ℕ) (init : List ℕ) :
    (colourRecon codes cds init).length = init.length := by
  unfold colourRecon
  induction codes.zip cds with
  | nil => rfl
  | cons p l ih => rw [List.foldr_cons, length_reconStep, ih]

section Recon

variable {n m : ℕ} {G : MultiGraph (Fin n) (Fin m)}

/-- **Reading the steps backwards recovers the indices of a colouring passing every test.** -/
theorem colourRecon_eq :
    ∀ (ss : List (EulerStep (Fin n) (Fin m))) (S : FlatState (Fin n) (Fin m)),
      FlatState.LegalRun G S ss → (S.run ss).alive = ∅ →
      ∀ (a : Fin n → Fin q) (init : List ℕ), init.length = n → AllPass S ss a →
      ∀ y ∈ S.alive, (colourRecon (ss.map EulerStep.code)
        ((ss.map EulerStep.code).map fun s => colourDigit s (List.ofFn fun y => (a y).val))
          init).getD y.val 0 = (a y).val := by
  intro ss
  induction ss with
  | nil => intro S _ hS a init _ _ y hy; simp [FlatState.run] at hS; simp [hS] at hy
  | cons s ss ih =>
    intro S hL hS a init hinit hP y hy
    have hlen : (colourRecon (ss.map EulerStep.code) ((ss.map EulerStep.code).map fun s =>
        colourDigit s (List.ofFn fun y => (a y).val)) init).length = n := by
      rw [length_colourRecon, hinit]
    rw [List.map_cons, List.map_cons, colourRecon_cons]
    cases s with
    | parallel e f =>
      simp only [reconStep, EulerStep.code]
      exact ih _ hL.2 hS a init hinit hP y hy
    | isolated z =>
      simp only [reconStep, EulerStep.code, ite_true]
      by_cases hyz : y = z
      · subst hyz
        rw [getD_set_self _ (by rw [hlen]; exact y.2)]
        simp [colourDigit]
      · rw [getD_set_ne _ (fun h => hyz (Fin.ext h.symm))]
        exact ih _ hL.2 hS a init hinit hP y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
    | degreeTwo z u v e₁ e₂ =>
      obtain ⟨_, huA, _, _, _, _, _, _, hu, hv, huv⟩ := hL.1
      obtain ⟨hauv, hP'⟩ := hP
      have hrest := ih _ hL.2 hS a init hinit hP'
      have huA' : u ∈ (S.next (.degreeTwo z u v e₁ e₂)).alive :=
        Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨hu, huA⟩⟩
      simp only [reconStep, EulerStep.code]
      simp only [show ((2 : ℕ) = 1) = False from by decide, ite_false, ite_true]
      by_cases hyz : y = z
      · subst hyz
        rw [getD_set_self _ (by rw [List.length_set, hlen]; exact y.2)]
        simp [colourDigit]
      · rw [getD_set_ne _ (fun h => hyz (Fin.ext h.symm))]
        by_cases hyv : y = v
        · subst hyv
          rw [getD_set_self _ (by rw [hlen]; exact y.2), hrest u huA', hauv]
        · rw [getD_set_ne _ (fun h => hyv (Fin.ext h.symm))]
          exact hrest y (Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩)

/-- **Reading arbitrary digits backwards gives a colouring passing every test**, whose digits
are the given ones. Vertices already removed keep their initial entries. -/
theorem colourRecon_spec :
    ∀ (ss : List (EulerStep (Fin n) (Fin m))) (S : FlatState (Fin n) (Fin m)),
      FlatState.LegalRun G S ss → (S.run ss).alive = ∅ →
      ∀ (cds : List ℕ), cds.length = ss.length →
      (∀ p ∈ (ss.map EulerStep.code).zip cds, p.2 < colourRadix q p.1) →
      ∀ (init : List ℕ), init.length = n →
      (∀ y : Fin n, y ∉ S.alive →
        (colourRecon (ss.map EulerStep.code) cds init).getD y.val 0 = init.getD y.val 0) ∧
      (∀ y ∈ S.alive, (colourRecon (ss.map EulerStep.code) cds init).getD y.val 0 < q) ∧
      ∀ a : Fin n → Fin q,
        (∀ y ∈ S.alive, (a y).val = (colourRecon (ss.map EulerStep.code) cds init).getD y.val 0) →
        AllPass S ss a ∧
          (ss.map EulerStep.code).map (fun s => colourDigit s (List.ofFn fun y => (a y).val)) =
            cds := by
  intro ss
  induction ss with
  | nil =>
    intro S _ hS cds hcds _ init _
    have hS' : S.alive = ∅ := hS
    have hc : cds = [] := List.length_eq_zero_iff.mp hcds
    subst hc
    refine ⟨fun y _ => rfl, fun y hy => by simp [hS'] at hy, fun a _ => ⟨trivial, rfl⟩⟩
  | cons s ss ih =>
    intro S hL hS cds hcds hrad init hinit
    obtain ⟨d, ds, rfl⟩ : ∃ d ds, cds = d :: ds := by
      cases cds with
      | nil => simp at hcds
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hds : ds.length = ss.length := by simpa using hcds
    have hd : d < colourRadix q (EulerStep.code s) :=
      hrad (EulerStep.code s, d) (by simp)
    have hrad' : ∀ p ∈ (ss.map EulerStep.code).zip ds, p.2 < colourRadix q p.1 := fun p hp =>
      hrad p (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2, h3⟩ := ih _ hL.2 hS ds hds hrad' init hinit
    set R := colourRecon (ss.map EulerStep.code) ds init with hR
    have hlen : R.length = n := by rw [hR, length_colourRecon, hinit]
    rw [List.map_cons, colourRecon_cons]
    cases s with
    | parallel e f =>
      have hd0 : d = 0 := by simpa [colourRadix, EulerStep.code] using hd
      subst hd0
      simp only [reconStep, EulerStep.code]
      simp only [show ((0 : ℕ) = 1) = False from by decide, show ((0 : ℕ) = 2) = False from by
        decide, ite_false]
      refine ⟨h1, h2, fun a ha => ?_⟩
      obtain ⟨hp, hdig⟩ := h3 a ha
      exact ⟨hp, by rw [List.map_cons, hdig]; simp [colourDigit]⟩
    | isolated z =>
      have hzA : z ∈ S.alive := hL.1.1
      have hdq : d < q := by simpa [colourRadix, EulerStep.code] using hd
      simp only [reconStep, EulerStep.code, ite_true]
      have hzl : z.val < R.length := by rw [hlen]; exact z.2
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun a ha => ?_⟩
      · have hyz : z.val ≠ y.val := fun h => hy (by rw [← Fin.ext h]; exact hzA)
        rw [getD_set_ne _ hyz]
        exact h1 y fun h => hy (Finset.mem_of_mem_erase h)
      · by_cases hyz : y = z
        · subst hyz; rw [getD_set_self _ hzl]; exact hdq
        · rw [getD_set_ne _ (fun h => hyz (Fin.ext h.symm))]
          exact h2 y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
      · have ha' : ∀ y ∈ (S.next (.isolated z)).alive, (a y).val = R.getD y.val 0 := by
          intro y hy
          have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
          rw [ha y (Finset.mem_of_mem_erase hy), getD_set_ne _ (fun h => hyz (Fin.ext h.symm))]
        obtain ⟨hp, hdig⟩ := h3 a ha'
        refine ⟨hp, ?_⟩
        rw [List.map_cons, hdig]
        have hz := ha z hzA
        rw [getD_set_self _ hzl] at hz
        simp [colourDigit, hz]
    | degreeTwo z u v e₁ e₂ =>
      obtain ⟨hzA, huA, hvA, _, _, _, _, _, hu, hv, huv⟩ := hL.1
      have hdq : d < q := by simpa [colourRadix, EulerStep.code] using hd
      have huA' : u ∈ (S.next (.degreeTwo z u v e₁ e₂)).alive :=
        Finset.mem_erase.mpr ⟨huv, Finset.mem_erase.mpr ⟨hu, huA⟩⟩
      simp only [reconStep, EulerStep.code]
      simp only [show ((2 : ℕ) = 1) = False from by decide, ite_false, ite_true]
      have hzl : z.val < (R.set v.val (R.getD u.val 0)).length := by
        rw [List.length_set, hlen]; exact z.2
      have hvl : v.val < R.length := by rw [hlen]; exact v.2
      have hzv : z.val ≠ v.val := fun h => hv (Fin.ext h).symm
      have hzu : z.val ≠ u.val := fun h => hu (Fin.ext h).symm
      have hvu : v.val ≠ u.val := fun h => huv (Fin.ext h).symm
      -- the entries after the step
      have hgz : ((R.set v.val (R.getD u.val 0)).set z.val d).getD z.val 0 = d :=
        getD_set_self _ hzl _ _
      have hgv : ((R.set v.val (R.getD u.val 0)).set z.val d).getD v.val 0 = R.getD u.val 0 := by
        rw [getD_set_ne _ hzv, getD_set_self _ hvl]
      have hgo : ∀ y : Fin n, y ≠ z → y ≠ v →
          ((R.set v.val (R.getD u.val 0)).set z.val d).getD y.val 0 = R.getD y.val 0 := by
        intro y hyz hyv
        rw [getD_set_ne _ (fun h => hyz (Fin.ext h.symm)), getD_set_ne _
            (fun h => hyv (Fin.ext h.symm))]
      have hmem : ∀ y ∈ S.alive, y ≠ z → y ≠ v → y ∈ (S.next (.degreeTwo z u v e₁ e₂)).alive :=
        fun y hy hyz hyv => Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyz, hy⟩⟩
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun a ha => ?_⟩
      · have hyz : y ≠ z := fun h => hy (h ▸ hzA)
        have hyv : y ≠ v := fun h => hy (h ▸ hvA)
        rw [hgo y hyz hyv]
        exact h1 y fun h => hy (FlatState.alive_next_subset _ h)
      · by_cases hyz : y = z
        · subst hyz; rw [hgz]; exact hdq
        · by_cases hyv : y = v
          · subst hyv; rw [hgv]; exact h2 u huA'
          · rw [hgo y hyz hyv]; exact h2 y (hmem y hy hyz hyv)
      · have ha' : ∀ y ∈ (S.next (.degreeTwo z u v e₁ e₂)).alive, (a y).val = R.getD y.val 0 := by
          intro y hy
          have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
          have hyz : y ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          rw [ha y (FlatState.alive_next_subset _ hy), hgo y hyz hyv]
        obtain ⟨hp, hdig⟩ := h3 a ha'
        have hau : (a u).val = R.getD u.val 0 := ha' u huA'
        have hav : (a v).val = R.getD u.val 0 := by rw [ha v hvA, hgv]
        have haz : (a z).val = d := by rw [ha z hzA, hgz]
        refine ⟨⟨Fin.ext (hau.trans hav.symm), hp⟩, ?_⟩
        rw [List.map_cons, hdig]
        simp [colourDigit, haz]

end Recon

/-! ### The shore classes -/

section Shores

variable {n : ℕ}

/-- Join the shore classes of the endpoints of an edge: the class of the second endpoint
moves to the root of the first, with parities so that the endpoints lie on opposite shores. -/
def shoreStepF (L : Fin n → Fin n × Bool) (p : Fin n × Fin n) : Fin n → Fin n × Bool :=
  if (L p.1).1 = (L p.2).1 then L
  else fun w => if (L w).1 = (L p.2).1 then
    ((L p.1).1, xor (L w).2 (xor (L p.2).2 (xor (L p.1).2 true))) else L w

/-- The invariants of the shore classes after the edges `done`, for the edges `all`. -/
structure ShoreInv (all : List (Fin n × Fin n)) (L : Fin n → Fin n × Bool)
    (done : List (Fin n × Fin n)) : Prop where
  root : ∀ w, L (L w).1 = ((L w).1, false)
  side : ∀ s : Fin n → Bool, (∀ p ∈ all, s p.1 ≠ s p.2) → ∀ w, s w = xor (s (L w).1) (L w).2
  edge : (∃ s : Fin n → Bool, ∀ p ∈ all, s p.1 ≠ s p.2) →
    ∀ p ∈ done, (L p.1).1 = (L p.2).1 ∧ (L p.1).2 ≠ (L p.2).2

theorem shoreInv_step {all : List (Fin n × Fin n)} {L : Fin n → Fin n × Bool}
    {done : List (Fin n × Fin n)} (h : ShoreInv all L done) {p : Fin n × Fin n}
    (hp : p ∈ all) : ShoreInv all (shoreStepF L p) (done ++ [p]) := by
  by_cases hr : (L p.1).1 = (L p.2).1
  · have hL : shoreStepF L p = L := by simp [shoreStepF, hr]
    rw [hL]
    refine ⟨h.root, h.side, fun hs q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.edge hs q hq
    · rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨s, hs⟩ := hs
      refine ⟨hr, fun hpar => ?_⟩
      have h1 := h.side s hs q.1
      have h2 := h.side s hs q.2
      rw [hr, hpar] at h1
      exact hs q hp (h1.trans h2.symm)
  · have hx := h.root p.1
    have hy := h.root p.2
    refine ⟨fun w => ?_, fun s hs w => ?_, fun hs q hq => ?_⟩
    · simp only [shoreStepF, hr, ite_false]
      by_cases hw : (L w).1 = (L p.2).1
      · rw [ite_eq_left hw]
        simp only
        rw [ite_eq_right (by rw [hx]; exact hr), hx]
      · rw [ite_eq_right hw, h.root w, ite_eq_right hw]
    · simp only [shoreStepF, hr, ite_false]
      by_cases hw : (L w).1 = (L p.2).1
      · rw [ite_eq_left hw]
        simp only
        have e1 := h.side s hs w
        have e2 := h.side s hs p.2
        have e3 := h.side s hs p.1
        have e4 := hs p hp
        rw [hw] at e1
        revert e1 e2 e3 e4
        cases s w <;> cases s p.1 <;> cases s p.2 <;> cases s (L p.1).1 <;> cases s (L p.2).1 <;>
          cases (L w).2 <;> cases (L p.1).2 <;> cases (L p.2).2 <;> simp
      · rw [ite_eq_right hw]
        exact h.side s hs w
    · simp only [shoreStepF, hr, ite_false]
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨he, hpar⟩ := h.edge hs q hq
        by_cases hw : (L q.1).1 = (L p.2).1
        · rw [ite_eq_left hw, ite_eq_left (he ▸ hw)]
          refine ⟨rfl, ?_⟩
          simp only
          revert hpar
          cases (L q.1).2 <;> cases (L q.2).2 <;> cases (L p.2).2 <;> cases (L p.1).2 <;> simp
        · rw [ite_eq_right hw, ite_eq_right (he ▸ hw)]
          exact ⟨he, hpar⟩
      · rw [List.mem_singleton] at hq
        subst hq
        rw [ite_eq_right hr, ite_eq_left rfl]
        refine ⟨rfl, ?_⟩
        simp only
        cases (L q.1).2 <;> cases (L q.2).2 <;> simp

theorem shoreInv_foldl {all : List (Fin n × Fin n)} :
    ∀ (ps : List (Fin n × Fin n)) (L : Fin n → Fin n × Bool) (done : List (Fin n × Fin n)),
      (∀ p ∈ ps, p ∈ all) → ShoreInv all L done →
      ShoreInv all (ps.foldl shoreStepF L) (done ++ ps) := by
  intro ps
  induction ps with
  | nil => intro L done _ h; simpa using h
  | cons p ps ih =>
    intro L done hps h
    rw [List.foldl_cons]
    have := ih (shoreStepF L p) (done ++ [p]) (fun x hx => hps x (List.mem_cons_of_mem _ hx))
      (shoreInv_step h (hps p List.mem_cons_self))
    simpa using this

/-- The shore classes of a list of edges. -/
def shoreClasses (all : List (Fin n × Fin n)) : Fin n → Fin n × Bool :=
  all.foldl shoreStepF fun w => (w, false)

theorem shoreClasses_inv (all : List (Fin n × Fin n)) : ShoreInv all (shoreClasses all) all := by
  have h := shoreInv_foldl (all := all) all (fun w => (w, false)) [] (fun _ h => h)
    ⟨fun _ => rfl, fun s _ w => by simp, fun _ p hp => by simp at hp⟩
  simpa [shoreClasses] using h

/-- The shore assignment with the shores `t` at the roots of the classes. -/
def shoreOf (L : Fin n → Fin n × Bool) (t : Fin n → Bool) : Fin n → Bool :=
  fun w => xor (t (L w).1) (L w).2

/-- **The proper shore assignments are the free choices at the roots.** -/
theorem shoreClasses_spec (all : List (Fin n × Fin n))
    (hbip : ∃ s : Fin n → Bool, ∀ p ∈ all, s p.1 ≠ s p.2) :
    (∀ t : Fin n → Bool, ∀ p ∈ all, shoreOf (shoreClasses all) t p.1 ≠
      shoreOf (shoreClasses all) t p.2) ∧
    (∀ t : Fin n → Bool, ∀ r, (shoreClasses all r).1 = r →
      shoreOf (shoreClasses all) t r = t r) ∧
    (∀ s : Fin n → Bool, (∀ p ∈ all, s p.1 ≠ s p.2) → shoreOf (shoreClasses all) s = s) := by
  have h := shoreClasses_inv all
  refine ⟨fun t p hp => ?_, fun t r hr => ?_, fun s hs => ?_⟩
  · obtain ⟨he, hpar⟩ := h.edge hbip p hp
    unfold shoreOf
    rw [he]
    revert hpar
    cases t (shoreClasses all p.2).1 <;> cases (shoreClasses all p.1).2 <;>
      cases (shoreClasses all p.2).2 <;> simp
  · have := h.root r
    rw [hr] at this
    unfold shoreOf
    rw [hr, this]
    simp
  · funext w
    exact (h.side s hs w).symm

end Shores

/-! ### Mixed radix -/

/-- The value of digits with radices, least significant first. -/
def mixedValue : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => p.2 + p.1 * mixedValue l

/-- The digits of a natural for the radices `rs`, least significant first. -/
def mixedDecode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, N => N % r :: mixedDecode rs (N / r)

theorem mixedValue_lt : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 < p.1) →
    mixedValue l < (l.map Prod.fst).prod := by
  intro l
  induction l with
  | nil => intro _; simp [mixedValue]
  | cons p l ih =>
    intro h
    have hp := h p List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [mixedValue, List.map_cons, List.prod_cons]
    have : p.1 * mixedValue l + p.1 ≤ p.1 * (l.map Prod.fst).prod := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hl
    omega

theorem mixedDecode_value : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 < p.1) →
    mixedDecode (l.map Prod.fst) (mixedValue l) = l.map Prod.snd := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro h
    have hp := h p List.mem_cons_self
    simp only [List.map_cons, mixedDecode, mixedValue]
    have h0 : 0 < p.1 := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.add_mul_div_left _ _ h0,
      Nat.div_eq_of_lt hp, zero_add, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem length_mixedDecode : ∀ (rs : List ℕ) (N : ℕ), (mixedDecode rs N).length = rs.length := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rs ih => intro N; simp [mixedDecode, ih]

theorem mixedValue_decode : ∀ (rs : List ℕ) (N : ℕ), N < rs.prod →
    mixedValue (rs.zip (mixedDecode rs N)) = N ∧
      ∀ p ∈ rs.zip (mixedDecode rs N), p.2 < p.1 := by
  intro rs
  induction rs with
  | nil => intro N h; simp at h; subst h; exact ⟨rfl, by simp⟩
  | cons r rs ih =>
    intro N h
    rw [List.prod_cons] at h
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, zero_mul] at h; omega
      · exact h0
    have hN : N / r < rs.prod := by
      rw [Nat.div_lt_iff_lt_mul hr, mul_comm]; exact h
    obtain ⟨h1, h2⟩ := ih (N / r) hN
    simp only [mixedDecode, List.zip_cons_cons, mixedValue, h1]
    refine ⟨Nat.mod_add_div N r, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.mod_lt _ hr
    · exact h2 p hp

theorem mixedValue_append (l₁ l₂ : List (ℕ × ℕ)) :
    mixedValue (l₁ ++ l₂) = mixedValue l₁ + (l₁.map Prod.fst).prod * mixedValue l₂ := by
  induction l₁ with
  | nil => simp [mixedValue]
  | cons p l ih => simp only [List.cons_append, mixedValue, ih, List.map_cons, List.prod_cons]; ring

theorem mixedDecode_append : ∀ (rs₁ rs₂ : List ℕ) (N : ℕ),
    mixedDecode (rs₁ ++ rs₂) N = mixedDecode rs₁ N ++ mixedDecode rs₂ (N / rs₁.prod) := by
  intro rs₁
  induction rs₁ with
  | nil => intro rs₂ N; simp [mixedDecode]
  | cons r rs ih =>
    intro rs₂ N
    simp only [List.cons_append, mixedDecode, ih, List.prod_cons, Nat.div_div_eq_div_mul]

end SymPlGH.Paper.RealHadamard
