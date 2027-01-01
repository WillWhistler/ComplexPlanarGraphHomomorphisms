module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysTerms
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLayerScan
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSystemPrints

/-!
# The printed bit system of a closed expression

See Lemma 17.27. The printed bit data of a closed expression
(`qSkelOf`) are the number of variables and, for every occurrence in the order of the layers, the code of its atom and
the variables of its ports (`emitE`): variable `0` is pinned to one, and the output bits of the occurrences take the
variables `1, 2, …`. At the local tables of the atoms (`QLocal`: rows, attachment row, constant, linear
coefficients, pairs and fixed exponent, read by `tab` at the codes) the printed system (`qSysOf`) has the pinned row,
the local rows at the port variables, the phase of the terms of all occurrences and the attachment rows with the fixed
exponents. It is a print of the bit system of the expression (`qSysPrints`), with the occurrences in the order of the
layers: the bits of the wires are read at their variables (`PExpr.locI`), and a solution of the bit system is read
back at the locations carrying each variable (`locI_consistent`, `locI_fresh_surj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped BigOperators

/-- **The local table of an atom**: its rows, its attachment row, its constant, its linear coefficients, its pairs and
its fixed exponent. -/
abbrev QLocal := List (List Bool × Bool) × List Bool × Fin 4 × List (Fin 4) × List (ℕ × ℕ) × Fin 4

/-- **The printed bit data**: the number of variables and, for every occurrence, the code of its atom and the variables
of its ports. -/
abbrev QSkel (Oc : Type) := ℕ × List (Oc × List ℕ)

/-- The terms of the local phase of an occurrence at the variables of its ports; the constant sits at the pinned
variable `0`. -/
def localTerms (t : QLocal) (ids : List ℕ) : List QTerm :=
  (false, t.2.2.1, some 0, none) :: (t.2.2.2.1.mapIdx (fun k a => (false, a, ids[k]?, none)) ++
    t.2.2.2.2.1.map fun p => (true, 0, ids[p.1]?, ids[p.2]?))

variable {Oc : Type}

/-- The terms of the phase of printed bit data. -/
def skelTerms (tab : Oc → QLocal) (occs : List (Oc × List ℕ)) : List QTerm :=
  occs.flatMap fun oi => localTerms (tab oi.1) oi.2

/-- The row pinning the variable `0` to one. -/
def pinRow (w : ℕ) : BoolParityRow := (scatter w [0] [true], true)

/-- The polar form of a printed phase at a pair of unit vectors. -/
def termsMatrix (w : ℕ) (ts : List QTerm) (i j : Fin w) : Bool :=
  decide (termsPolar ts (Pi.single i (1 : ZMod 2)) (Pi.single j 1) = 1)

/-- A printed phase at the unit vectors. -/
def termsPhases (w : ℕ) (ts : List QTerm) (i : Fin w) : Fin 4 := termsQuad ts (Pi.single i (1 : ZMod 2))

/-- **The printed bit system of printed bit data at local tables.** -/
def qSysOf (tab : Oc → QLocal) (sk : QSkel Oc) : QSystem :=
  (((sk.1, pinRow sk.1 :: sk.2.flatMap fun oi => (tab oi.1).1.map fun r => (scatter sk.1 oi.2 r.1, r.2)),
    (booleanMatrixOfFn (termsMatrix sk.1 (skelTerms tab sk.2)),
      List.ofFn (termsPhases sk.1 (skelTerms tab sk.2)))),
    sk.2.map fun oi => (scatter sk.1 oi.2 (tab oi.1).2.1, (tab oi.1).2.2.2.2.2))

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)}

/-- The variables of the empty input word. -/
def noIds : WordBit nb ([] : List (Fin n)) → ℕ := fun b => (b : Empty).elim

/-- The atom of an occurrence among the layers. -/
theorem layers_atomOf (s : Fin n → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e),
    ((PExpr.layers s e)[(PExpr.occEquiv e k : ℕ)]'(by rw [PExpr.length_layers]; exact (PExpr.occEquiv e k).isLt)).2.2 =
      PExpr.atomOf e k
  | _, _, .atom _, _ => rfl
  | _, _, .id _, k => (k : Empty).elim
  | _, _, .comp f g, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · have hk : ((PExpr.occEquiv (.comp f g) (Sum.inl k) : Fin _) : ℕ) = PExpr.occEquiv f k := rfl
      simp only [PExpr.layers, hk]
      rw [List.getElem_append_left (by rw [PExpr.length_layers]; exact (PExpr.occEquiv f k).isLt)]
      exact layers_atomOf s f k
    · have hk : ((PExpr.occEquiv (.comp f g) (Sum.inr k) : Fin _) : ℕ) =
          PExpr.occCount f + PExpr.occEquiv g k := rfl
      simp only [PExpr.layers, hk]
      rw [List.getElem_append_right (by rw [PExpr.length_layers]; omega)]
      simp only [PExpr.length_layers, Nat.add_sub_cancel_left]
      exact layers_atomOf s g k
  | _, _, .tensor f g, k => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · have hk : ((PExpr.occEquiv (.tensor f g) (Sum.inl k) : Fin _) : ℕ) = PExpr.occEquiv f k := rfl
      simp only [PExpr.layers, hk]
      rw [List.getElem_append_left (by rw [PExpr.length_layers]; exact (PExpr.occEquiv f k).isLt)]
      exact layers_atomOf s f k
    · have hk : ((PExpr.occEquiv (.tensor f g) (Sum.inr k) : Fin _) : ℕ) =
          PExpr.occCount f + PExpr.occEquiv g k := rfl
      simp only [PExpr.layers, hk]
      rw [List.getElem_append_right (by simp [PExpr.length_layers])]
      simp only [PExpr.length_layers, Nat.add_sub_cancel_left, List.getElem_map]
      exact layers_atomOf s g k

variable (s : Fin n → ℕ) (ocOf : A → Oc) (e : PExpr A inp out [] [])

/-- The variables of the ports of an occurrence of a closed expression. -/
def portIds (k : POcc e) : List ℕ := (portLocs nb e k).map (PExpr.locI nb e 1 (noIds nb))

/-- **The printed bit data of a closed expression**: the pinned variable and one variable per output bit of an
occurrence; for every occurrence in the order of the layers, the code of its atom and the variables of its ports. -/
def qSkelOf : QSkel Oc :=
  (1 + PExpr.nOut nb e, List.ofFn fun j : Fin (PExpr.occCount e) =>
    (ocOf (PExpr.atomOf e ((PExpr.occEquiv e).symm j)), portIds nb e ((PExpr.occEquiv e).symm j)))

/-- **The pass over the layers prints the bit data**: the codes of the atoms of the layers with the recorded port
variables. -/
theorem zip_layers_emitE :
    ((PExpr.layers s e).map fun l => ocOf l.2.2).zip (emitE nb e 1 (noIds nb)) = (qSkelOf nb ocOf e).2 := by
  apply List.ext_getElem
  · simp [qSkelOf, PExpr.length_layers, length_emitE]
  · intro j h₁ h₂
    have hj : j < PExpr.occCount e := by simpa [qSkelOf] using h₂
    have hk : ((PExpr.occEquiv e ((PExpr.occEquiv e).symm ⟨j, hj⟩) : Fin _) : ℕ) = j := by simp
    simp only [qSkelOf, List.getElem_zip, List.getElem_map, List.getElem_ofFn]
    refine Prod.ext ?_ ?_
    · show ocOf ((PExpr.layers s e)[j]'(by rw [PExpr.length_layers]; exact hj)).2.2 = _
      congr 1
      have := layers_atomOf s e ((PExpr.occEquiv e).symm ⟨j, hj⟩)
      simp only [hk] at this
      exact this
    · show (emitE nb e 1 (noIds nb))[j]'(by rw [length_emitE]; exact hj) = _
      have := emitE_get nb e 1 (noIds nb) ((PExpr.occEquiv e).symm ⟨j, hj⟩)
      simp only [hk] at this
      exact this

/-! ## The print -/

/-- The variable index of a location lies in the range of the closed variables. -/
theorem locI_closed_range (l : Loc nb e) :
    1 ≤ PExpr.locI nb e 1 (noIds nb) l ∧ PExpr.locI nb e 1 (noIds nb) l < 1 + PExpr.nOut nb e := by
  rcases locI_range nb e 1 (noIds nb) l with ⟨b, -⟩ | h
  · exact (b : Empty).elim
  · exact h

/-- **The bits of the wires read at their variables.** -/
def qPhi : (Fin (1 + PExpr.nOut nb e) → ZMod 2) →ₗ[ZMod 2] (WireBit nb e → ZMod 2) where
  toFun x b := varVal x (some (PExpr.wireI nb e 1 (noIds nb) b))
  map_add' x y := funext fun _ => varVal_add x y _
  map_smul' c x := funext fun _ => varVal_smul c x _

/-- The closed value of `qPhi x` at a location is the variable value. -/
theorem closedVal_qPhi (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) (l : Loc nb e) :
    closedVal nb e (qPhi nb e x) l = varVal x (some (PExpr.locI nb e 1 (noIds nb) l)) := by
  rcases l with b | b | b
  · rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- The closed values at the port locations of an occurrence are the variable values at its port
    indices. -/
theorem map_closedVal_qPhi (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) (k : POcc e) :
    (portLocs nb e k).map (closedVal nb e (qPhi nb e x)) = (portIds nb e k).map fun i => varVal x (some i) := by
  simp only [portIds, List.map_map]
  exact List.map_congr_left fun l _ => closedVal_qPhi nb e x l

variable (T : QBitTable A)

/-- **The bit system at the read bits** consists of the local rows at the port variables; the identities hold. -/
theorem global_qPhi_iff (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) :
    globalMap nb e T (qPhi nb e x) = globalTarget nb e T ↔
      ∀ k, ∀ r ∈ T.rowsT (PExpr.atomOf e k),
        listDot r.1 ((portIds nb e k).map fun i => varVal x (some i)) = boolToF2 r.2 := by
  rw [globalMap_eq_iff]
  simp only [globalRows, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and]
  constructor
  · intro h k r hr
    have := h _ (Or.inr ⟨k, r, hr, rfl⟩)
    rwa [locForm_apply, map_closedVal_qPhi] at this
  · rintro h g (⟨p, hp, rfl⟩ | ⟨k, r, hr, rfl⟩)
    · show (locProj nb e p.1 - locProj nb e p.2) _ = 0
      rw [LinearMap.sub_apply, locProj_apply, locProj_apply, closedVal_qPhi, closedVal_qPhi,
        locI_idLocs nb e 1 (noIds nb) p hp, sub_self]
    · show locForm nb e r.1 (portLocs nb e k) _ = _
      rw [locForm_apply, map_closedVal_qPhi]
      exact h k r hr

open Classical in
/-- **A solution of the bit system read back at its variables**: the variable `0` is one, and every other variable
takes the bit at a location carrying it. -/
def qPsi (y : WireBit nb e → ZMod 2) : Fin (1 + PExpr.nOut nb e) → ZMod 2 := fun i =>
  if (i : ℕ) = 0 then 1 else
    if h : ∃ l, PExpr.locI nb e 1 (noIds nb) l = i then closedVal nb e y h.choose else 0

/-- A solution of the global system takes equal values at identified locations. -/
theorem idLocs_of_global (y : WireBit nb e → ZMod 2) (hy : globalMap nb e T y = globalTarget nb e T) :
    ∀ p ∈ idLocs nb e, closedVal nb e y p.1 = closedVal nb e y p.2 := by
  intro p hp
  have h := (globalMap_eq_iff nb e T y).1 hy (locProj nb e p.1 - locProj nb e p.2, 0)
    (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  rw [LinearMap.sub_apply, locProj_apply, locProj_apply] at h
  exact sub_eq_zero.1 h

/-- On solutions of the global system, `qPhi` inverts `qPsi`. -/
theorem qPhi_qPsi (y : WireBit nb e → ZMod 2) (hy : globalMap nb e T y = globalTarget nb e T) :
    qPhi nb e (qPsi nb e y) = y := by
  funext b
  have hr := locI_closed_range nb e (Sum.inl b)
  have hex : ∃ l, PExpr.locI nb e 1 (noIds nb) l = PExpr.wireI nb e 1 (noIds nb) b := ⟨Sum.inl b, rfl⟩
  show varVal (qPsi nb e y) (some (PExpr.wireI nb e 1 (noIds nb) b)) = y b
  have hr' : PExpr.wireI nb e 1 (noIds nb) b < 1 + PExpr.nOut nb e := hr.2
  have h1 : 1 ≤ PExpr.wireI nb e 1 (noIds nb) b := hr.1
  have hne : PExpr.wireI nb e 1 (noIds nb) b ≠ 0 := by omega
  simp only [varVal, hr', ↓reduceDIte, qPsi, hne, ↓reduceIte, hex]
  exact locI_consistent nb e 1 (noIds nb) (fun a => Empty.elim a) (fun b => Empty.elim b) _
    (idLocs_of_global nb e T y hy) _ (Sum.inl b) hex.choose_spec

/-- On assignments pinned to `1`, `qPsi` inverts `qPhi`. -/
theorem qPsi_qPhi (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) (hx : x ⟨0, by omega⟩ = 1) :
    qPsi nb e (qPhi nb e x) = x := by
  funext i
  by_cases h0 : (i : ℕ) = 0
  · have : i = ⟨0, by omega⟩ := Fin.ext h0
    simp only [qPsi, ↓reduceIte, this, hx]
  · have hex : ∃ l, PExpr.locI nb e 1 (noIds nb) l = i :=
      locI_fresh_surj nb e 1 (noIds nb) i (by omega) i.isLt
    simp only [qPsi, h0, ↓reduceIte, hex, ↓reduceDIte, closedVal_qPhi, hex.choose_spec, varVal, i.isLt]

/-- The pin row holds iff the first variable is `1`. -/
theorem rowHolds_pinRow (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) :
    RowHolds _ (pinRow (1 + PExpr.nOut nb e)) x ↔ x ⟨0, by omega⟩ = 1 := by
  rw [pinRow]
  refine (rowHolds_scatter [0] ([true], true) x).trans ?_
  simp [listDot, boolToF2, varVal]

variable {nb e} {tab : Oc → QLocal} {ocOf}

/-! ## The printed phase -/

/-- The variable values at the listed indices. -/
theorem getD_map_varVal {w : ℕ} (x : Fin w → ZMod 2) (ids : List ℕ) (p : ℕ) :
    (ids.map fun i => varVal x (some i)).getD p 0 = varVal x ids[p]? := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ids[p]? <;> rfl

/-- The sum of the linear terms. -/
theorem linTerms_sum {w : ℕ} (x : Fin w → ZMod 2) : ∀ (lin : List (Fin 4)) (ids : List ℕ),
    ((lin.mapIdx fun k a => ((false, a, ids[k]?, none) : QTerm)).map (termVal x)).sum =
      (List.zipWith (fun a b => ((a.val : ℕ) : ZMod 4) * z4OfF2 b) lin (ids.map fun i => varVal x (some i))).sum
  | [], _ => rfl
  | a :: lin, [] => by
    simp only [List.getElem?_nil, List.map_nil, List.zipWith_nil_right, List.sum_nil]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 ht
    simp [termVal, varVal]
  | a :: lin, i :: ids => by
    rw [List.mapIdx_cons, List.map_cons, List.sum_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [linTerms_sum x lin ids]
    rfl

/-- **The local terms of an occurrence sum to its local exponent** at the port variables, the pinned variable being
one. -/
theorem localTerms_sum {w : ℕ} (t : QLocal) (ids : List ℕ) (x : Fin w → ZMod 2) (hx : varVal x (some 0) = 1) :
    ((localTerms t ids).map (termVal x)).sum =
      polyVal ((t.2.2.1.val : ℕ) : ZMod 4) t.2.2.2.1 t.2.2.2.2.1 (ids.map fun i => varVal x (some i)) := by
  simp only [localTerms, List.map_cons, List.sum_cons, List.map_append, List.sum_append, polyVal,
    linTerms_sum, List.map_map, getD_map_varVal]
  simp only [termVal, hx, Bool.false_eq_true, ↓reduceIte]
  have h1 : z4OfF2 (1 : ZMod 2) = 1 := rfl
  rw [h1, mul_one, add_assoc]
  rfl

/-- Summing over a flat map sums the inner sums. -/
theorem sum_map_flatMap {α β : Type} (g : α → List β) (h : β → ZMod 4) : ∀ l : List α,
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap g h l,
      List.map_cons, List.sum_cons]

variable {κa : A → ZMod 4}

/-- **The local tables read at the codes are the bit tables of the atoms** with the fixed exponents `κa`. -/
structure QLocalAgrees (tab : Oc → QLocal) (ocOf : A → Oc) (T : QBitTable A) (κa : A → ZMod 4) : Prop where
  rows : ∀ a, (tab (ocOf a)).1 = T.rowsT a
  att : ∀ a, (tab (ocOf a)).2.1 = T.attT a
  const : ∀ a, (((tab (ocOf a)).2.2.1.val : ℕ) : ZMod 4) = T.const a
  lin : ∀ a, (tab (ocOf a)).2.2.2.1 = T.lin a
  quad : ∀ a, (tab (ocOf a)).2.2.2.2.1 = T.quad a
  κ : ∀ a, (((tab (ocOf a)).2.2.2.2.2.val : ℕ) : ZMod 4) = κa a

/-! ## The print -/

private theorem boolToF2_decide (c : ZMod 2) : boolToF2 (decide (c = 1)) = c := by
  revert c
  decide

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
