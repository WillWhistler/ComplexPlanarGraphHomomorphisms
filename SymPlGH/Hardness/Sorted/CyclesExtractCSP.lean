module

public import SymPlGH.Hardness.Sorted.CyclesExtractReading
public import SymPlGH.Hardness.Sorted.CyclesExtractPower
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode
public import SymPlGH.Statement.RawCodeRowwiseLabelPlane
public import SymPlGH.Problem.ZeroPinPartitionPolynomial

/-!
# The incidence network of a Boolean CSP instance

See Lemma 27.12. The numbered incidence code of a Boolean CSP
instance `I` (one edge per constraint port, variables on the left,
constraints on the right in port order), with the right rows relabelled
by the constraint labels (`labelledCode`), is a plane complete incidence
code whenever the numbered code is plane. Its incidence network carries
the instance: the network value with the constraint tables at the
constraints and the pin kernel of parameter `u` on every link is
`2^{#ports}` times the pinned value `zeroPinnedValue I u`
(`origValue_labelledCode_zeroPin`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Problem SymPlGH.Problem.CSP
open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes
open scoped BigOperators Classical

variable {R : Type} [CommSemiring R] (I : WeightedInstance R 2)
  (numbering : BooleanCSPIncidenceCodeOrder I)

/-- The constraint of an occurrence edge, as a row label. -/
def portLabel (lab : I.Constraint → ℕ) (row : Row (numbering.rawCode I).edgeCount) : ℕ :=
  match row.ports.head? with
  | some e => lab (numbering.occurrenceIndex.symm e).1
  | none => 0

/-- **The labelled incidence code**: the numbered incidence code with
every constraint row labelled by its constraint. -/
def labelledCode (lab : I.Constraint → ℕ) : RawCode :=
  (numbering.rawCode I).mapRowLabels (fun _ => 0) (portLabel I numbering lab)

/-- Every edge of the labelled incidence code occurs exactly once among the left ports. -/
theorem labelledCode_left_count (lab : I.Constraint → ℕ)
    (edge : Fin (labelledCode I numbering lab).edgeCount) :
    (sidePorts (labelledCode I numbering lab).left).count edge = 1 := by
  unfold labelledCode
  rw [RawCode.sidePorts_mapRowLabels_left]
  exact numbering.leftIncidence I edge

/-- Every edge of the labelled incidence code occurs exactly once among the right ports. -/
theorem labelledCode_right_count (lab : I.Constraint → ℕ)
    (edge : Fin (labelledCode I numbering lab).edgeCount) :
    (sidePorts (labelledCode I numbering lab).right).count edge = 1 := by
  unfold labelledCode
  rw [RawCode.sidePorts_mapRowLabels_right]
  exact numbering.rightIncidence I edge

/-- The labelled incidence code of a plane numbering is plane. -/
theorem labelledCode_isPlane (lab : I.Constraint → ℕ) (hplane : (numbering.rawCode I).IsPlane) :
    (labelledCode I numbering lab).IsPlane :=
  RawCode.isPlane_mapRowLabels _ _ _ hplane

/-! ### Rows of the labelled code -/

variable (lab : I.Constraint → ℕ)

/-- The labelled incidence code has one left row per variable. -/
theorem labelledCode_left_length :
    (labelledCode I numbering lab).left.length = Fintype.card I.Variable := by
  simp [labelledCode, RawCode.mapRowLabels, BooleanCSPIncidenceCodeOrder.rawCode]

/-- The labelled incidence code has one right row per constraint. -/
theorem labelledCode_right_length :
    (labelledCode I numbering lab).right.length = Fintype.card I.Constraint := by
  simp [labelledCode, RawCode.mapRowLabels, BooleanCSPIncidenceCodeOrder.rawCode]

/-- Relabelling rows does not change the ports of the left rows. -/
theorem mapRowLabels_left_ports (code : RawCode) (l r : Row code.edgeCount → ℕ)
    (k : Fin (code.mapRowLabels l r).left.length) :
    ((code.mapRowLabels l r).left.get k).ports =
      (code.left.get (Fin.cast (by simp [RawCode.mapRowLabels]) k)).ports := by
  change ((code.left.map fun (row : Row code.edgeCount) => row.mapLabel (fun _ => l row))[k.val]'k.isLt).ports = _
  simp only [List.getElem_map, Row.mapLabel, List.get_eq_getElem, Fin.val_cast]

/-- Relabelling rows does not change their ports. -/
theorem mapRowLabels_right_ports (code : RawCode) (l r : Row code.edgeCount → ℕ)
    (k : Fin (code.mapRowLabels l r).right.length) :
    ((code.mapRowLabels l r).right.get k).ports =
      (code.right.get (Fin.cast (by simp [RawCode.mapRowLabels]) k)).ports := by
  change ((code.right.map fun (row : Row code.edgeCount) => row.mapLabel (fun _ => r row))[k.val]'k.isLt).ports = _
  simp only [List.getElem_map, Row.mapLabel, List.get_eq_getElem, Fin.val_cast]

/-- The variable of the edges of a left row of the numbered code. -/
theorem rawCode_left_mem (k : Fin (numbering.rawCode I).left.length)
    (x : Fin (numbering.rawCode I).edgeCount) (hx : x ∈ ((numbering.rawCode I).left.get k).ports) :
    (numbering.occurrenceIndex.symm x).variable I =
      numbering.variableIndex.symm (Fin.cast (by simp [BooleanCSPIncidenceCodeOrder.rawCode]) k) := by
  revert hx
  change x ∈ ((List.ofFn fun row : Fin (Fintype.card I.Variable) =>
    ({ label := 0
       ports := List.ofFn fun port : Fin (numbering.variableArity I row) =>
        numbering.occurrenceIndex
          ((numbering.localIndex (numbering.variableIndex.symm row)).symm port).1 } :
          Row (numbering.rawCode I).edgeCount))[k.val]'(by
            have := k.isLt; simpa [BooleanCSPIncidenceCodeOrder.rawCode] using this)).ports → _
  rw [List.getElem_ofFn]
  intro hx
  obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hx
  rw [Equiv.symm_apply_apply]
  exact ((numbering.localIndex _).symm port).2

/-! ### Networks whose links are all legs -/

/-- When every link is a leg, the network value is a sum over the variable
colours of a product over the constraints of their local sums. -/
theorem origValue_legs {e : ℕ} {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]
    (N : Cycles.Net Lk Cn V) (hsrc : ∀ b, (N.src b).isRight = false)
    (Qt : Cn → Tensor e) (T : Lk → CubeMatrix e ℂ) :
    N.origValue Qt T = ∑ σ : V → Cube e, ∏ c, ∑ t : Fin (N.ar c) → Cube e,
      Qt c (List.ofFn t) * ∏ k, T (N.leg c k) (t k) (σ (N.tgt (N.leg c k))) := by
  have hempty : IsEmpty N.RightLinks := ⟨fun r => by simpa [hsrc r.1] using r.2⟩
  rw [Cycles.Net.origValue]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← N.colourEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Fintype.prod_sum (fun c (t : Fin (N.ar c) → Cube e) =>
    Qt c (List.ofFn t) * ∏ k, T (N.leg c k) (t k) (σ (N.tgt (N.leg c k))))]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hcomp : ∀ Y c, (N.colourEquiv (X, Y)) ∘ N.leg c = X c := fun Y c => by
    funext k; exact N.colourEquiv_leg (X, Y) c k
  have h1 : ∀ Y, ∏ c, Qt c (List.ofFn (N.colourEquiv (X, Y) ∘ N.leg c)) =
      ∏ c, Qt c (List.ofFn (X c)) := fun Y => Finset.prod_congr rfl (fun c _ => by rw [hcomp])
  have h2 : ∀ Y, ∏ b, T b (N.linkEnd σ (N.colourEquiv (X, Y)) b) (σ (N.tgt b)) =
      ∏ c, ∏ k, T (N.leg c k) (X c k) (σ (N.tgt (N.leg c k))) := by
    intro Y
    rw [← N.linkEquiv.prod_comp, Fintype.prod_sum_type,
      Fintype.prod_empty (fun a : N.RightLinks => T (N.linkEquiv (Sum.inr a))
        (N.linkEnd σ (N.colourEquiv (X, Y)) (N.linkEquiv (Sum.inr a))) (σ (N.tgt (N.linkEquiv (Sum.inr a))))),
      mul_one, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun k _ => ?_
    have hleg : N.linkEquiv (Sum.inl ⟨c, k⟩) = N.leg c k := rfl
    have hend : N.linkEnd σ (N.colourEquiv (X, Y)) (N.leg c k) = X c k := by
      change Sum.elim _ _ (N.src (N.leg c k)) = _
      rw [N.src_leg]
      exact N.colourEquiv_leg (X, Y) c k
    rw [hleg, hend]
  exact (congrArg₂ (· * ·) (h1 _) (h2 _)).trans Finset.prod_mul_distrib.symm

/-! ### The pinned value of the instance -/

section ZeroPin

open SymPlGH.SheetSelector

variable {K : Type} [Field K] [CharZero K] (f : K →+* ℂ) (bitEq : Fin 2 ≃ Cube 1)

/-- A Boolean constraint table read on lists of cube points of dimension one. -/
def listTable {m : ℕ} (sig : (Fin m → Fin 2) → K) (l : List (Cube 1)) : ℂ :=
  if h : l.length = m then f (sig fun p => bitEq.symm (l.get (Fin.cast h.symm p))) else 0

/-- One constraint: the local sum over the colours of its legs. -/
theorem local_sum {n m : ℕ} (h : n = m) (A : List (Cube 1) → ℂ) (sig : (Fin m → Fin 2) → K)
    (hA : ∀ l, A l = listTable f bitEq sig l) (κ : ℂ) (W : Fin n → Cube 1 → ℂ)
    (W' : Fin m → Fin 2 → K) (hW : ∀ p x, W p x = κ * f (W' (Fin.cast h p) (bitEq.symm x))) :
    ∑ t : Fin n → Cube 1, A (List.ofFn t) * ∏ p, W p (t p) =
      κ ^ m * f (∑ bits : Fin m → Fin 2, sig bits * ∏ p, W' p (bits p)) := by
  subst h
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin n)) bitEq).sum_comp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bits _ => ?_
  have hl : (List.ofFn ((Equiv.arrowCongr (Equiv.refl (Fin n)) bitEq) bits)).length = n :=
    List.length_ofFn
  rw [hA, listTable]
  simp only [hl, ↓reduceDIte, hW, Fin.cast_eq_self, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, List.get_ofFn,
    Fin.cast_cast, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_mul, map_prod]
  ring

variable (J : WeightedInstance K 2) (num : BooleanCSPIncidenceCodeOrder J)
  (lab : J.Constraint → ℕ)

/-- The variable of a left row of the labelled code. -/
def rowVar : Fin (labelledCode J num lab).left.length ≃ J.Variable :=
  (finCongr (labelledCode_left_length J num lab)).trans num.variableIndex.symm

/-- The constraint of a right row of the labelled code. -/
def rowCon : Fin (labelledCode J num lab).right.length ≃ J.Constraint :=
  (finCongr (labelledCode_right_length J num lab)).trans num.constraintIndex.symm

/-- The left row of an edge is the row of the variable of its occurrence. -/
theorem rowVar_varOf (x : Fin (labelledCode J num lab).edgeCount) :
    rowVar J num lab (varOf (labelledCode J num lab) (labelledCode_left_count J num lab) x) =
      (num.occurrenceIndex.symm x).variable J := by
  let q := (sidePortEquiv (labelledCode J num lab).left (labelledCode_left_count J num lab)).symm x
  have hx : x = ((labelledCode J num lab).left.get q.1).ports.get q.2 :=
    ((sidePortEquiv _ (labelledCode_left_count J num lab)).apply_symm_apply x).symm
  have hmem : x ∈ ((labelledCode J num lab).left.get q.1).ports := hx ▸ List.get_mem _ _
  have hmem' : x ∈ ((num.rawCode J).left.get
      (Fin.cast ((labelledCode_left_length J num lab).trans (num.rowCounts J).1.symm) q.1)).ports := by
    have := mapRowLabels_left_ports (num.rawCode J) (fun _ => 0) (portLabel J num lab) q.1
    exact this ▸ hmem
  rw [rawCode_left_mem J num _ x hmem']
  rfl

/-- The ports of each constraint row are the occurrence indices of that constraint. -/
theorem rawCode_right_ports (k : Fin (num.rawCode J).right.length) :
    ((num.rawCode J).right.get k).ports =
      List.ofFn fun port : Fin (num.constraintArity J (Fin.cast (num.rowCounts J).2 k)) =>
        num.occurrenceIndex ⟨num.constraintIndex.symm (Fin.cast (num.rowCounts J).2 k), port⟩ := by
  change ((List.ofFn fun row : Fin (Fintype.card J.Constraint) =>
    ({ label := 0
       ports := List.ofFn fun port : Fin (num.constraintArity J row) =>
        num.occurrenceIndex ⟨num.constraintIndex.symm row, port⟩ } :
          Row (num.rawCode J).edgeCount))[k.val]'(by
            have := k.isLt; simpa [BooleanCSPIncidenceCodeOrder.rawCode] using this)).ports = _
  rw [List.getElem_ofFn]
  rfl

/-- The ports of each right row of the labelled code are the occurrence indices of its constraint. -/
theorem labelled_right_ports (k : Fin (labelledCode J num lab).right.length) :
    ((labelledCode J num lab).right.get k).ports =
      List.ofFn fun port : Fin (J.arity (rowCon J num lab k)) =>
        num.occurrenceIndex ⟨rowCon J num lab k, port⟩ :=
  (mapRowLabels_right_ports (num.rawCode J) (fun _ => 0) (portLabel J num lab) k).trans
    (rawCode_right_ports J num _)

/-- Each right row of the labelled code has as many ports as the arity of its constraint. -/
theorem rowCon_ar (k : Fin (labelledCode J num lab).right.length) :
    ((labelledCode J num lab).right.get k).ports.length = J.arity (rowCon J num lab k) := by
  exact (congrArg List.length (labelled_right_ports J num lab k)).trans (List.length_ofFn)

/-- The legs of a right row are the occurrences of its constraint, in port order. -/
theorem rowCon_leg (k : Fin (labelledCode J num lab).right.length)
    (p : Fin ((labelledCode J num lab).right.get k).ports.length) :
    ((labelledCode J num lab).right.get k).ports.get p =
      num.occurrenceIndex ⟨rowCon J num lab k, Fin.cast (rowCon_ar J num lab k) p⟩ := by
  exact (List.get_of_eq (labelled_right_ports J num lab k) p).trans (List.get_ofFn _ _)

/-- The variable of a leg of a constraint row is the variable at that port. -/
theorem varOf_leg (k : Fin (labelledCode J num lab).right.length)
    (p : Fin ((labelledCode J num lab).right.get k).ports.length) :
    varOf (labelledCode J num lab) (labelledCode_left_count J num lab)
        (((labelledCode J num lab).right.get k).ports.get p) =
      (rowVar J num lab).symm (J.variableAt (rowCon J num lab k) (Fin.cast (rowCon_ar J num lab k) p)) := by
  rw [Equiv.eq_symm_apply, rowVar_varOf, rowCon_leg, Equiv.symm_apply_apply]
  rfl

/-- The Boolean tied edge with Walsh eigenvalues `(1,u)` is twice the pin kernel. -/
theorem tiedEdge_bit_zeroPin (u : K) (x y : Cube 1) :
    tiedEdge bitGroup (fun _ t => if t then f u else 1) x y =
      2 * f (zeroPinKernel u (bitEq.symm y) (bitEq.symm x)) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = fun _ => a := ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = fun _ => b := ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  have hxy : (bitEq.symm (fun _ => b) = bitEq.symm (fun _ => a)) ↔ a = b := by
    rw [bitEq.symm.injective.eq_iff]
    exact ⟨fun h => (congrFun h 0).symm, fun h => h ▸ rfl⟩
  have hsum : ∀ F : Cube 1 → ℂ, ∑ c, F c = F (fun _ => false) + F (fun _ => true) := fun F => by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  simp only [tiedEdge, Matrix.of_apply, tiedWeight, SymPlGH.Core.booleanCharacter, hsum,
    zeroPinKernel, Fin.prod_univ_one]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, map_div₀, map_add, map_one, map_ofNat]
    cases a <;> simp <;> ring
  · simp only [show ¬ (bitEq.symm (fun _ => b) = bitEq.symm (fun _ => a)) from fun h => hab (hxy.mp h),
      ↓reduceIte, map_div₀, map_sub, map_one, map_ofNat]
    cases a <;> cases b <;> simp_all <;> ring

/-- **The incidence network carries the pinned instance**: with the
constraint tables at the constraint rows and `κ` times the pin kernel of
parameter `u` on every link, the network value is `κ^{#ports}` times the
pinned value of the instance. -/
theorem origValue_labelledCode_zeroPin (u : K) (κ : ℂ)
    (Qt : Fin (labelledCode J num lab).right.length → Tensor 1)
    (T : Fin (labelledCode J num lab).edgeCount → CubeMatrix 1 ℂ)
    (hQ : ∀ k l, Qt k l = listTable f bitEq (J.signature (rowCon J num lab k)) l)
    (hT : ∀ b x y, T b x y = κ * f (zeroPinKernel u (bitEq.symm y) (bitEq.symm x))) :
    (incNet (labelledCode J num lab) (labelledCode_left_count J num lab)
        (labelledCode_right_count J num lab)).origValue Qt T =
      κ ^ (∑ c, J.arity c) * f (zeroPinnedValue J u) := by
  rw [origValue_legs _ (fun _ => rfl), zeroPinnedValue, map_sum, Finset.mul_sum,
    ← (Equiv.arrowCongr (rowVar J num lab) bitEq.symm).sum_comp]
  refine Finset.sum_congr (Finset.univ_eq_univ' _ _) fun σ _ => ?_
  set σ' := Equiv.arrowCongr (rowVar J num lab) bitEq.symm σ
  have hk : ∀ k, ∑ t : Fin ((labelledCode J num lab).right.get k).ports.length → Cube 1,
      Qt k (List.ofFn t) * ∏ p, T (((labelledCode J num lab).right.get k).ports.get p) (t p)
        (σ (varOf (labelledCode J num lab) (labelledCode_left_count J num lab)
          (((labelledCode J num lab).right.get k).ports.get p))) =
      κ ^ J.arity (rowCon J num lab k) * f (∑ bits : Fin (J.arity (rowCon J num lab k)) → Fin 2,
        J.signature (rowCon J num lab k) bits *
          ∏ p, zeroPinKernel u (σ' (J.variableAt (rowCon J num lab k) p)) (bits p)) := by
    intro k
    refine local_sum f bitEq (rowCon_ar J num lab k) (Qt k) (J.signature (rowCon J num lab k))
      (hQ k) κ (fun p x => T (((labelledCode J num lab).right.get k).ports.get p) x
        (σ (varOf (labelledCode J num lab) (labelledCode_left_count J num lab)
          (((labelledCode J num lab).right.get k).ports.get p))))
      (fun p b => zeroPinKernel u (σ' (J.variableAt (rowCon J num lab k) p)) b) fun p x => ?_
    refine (hT _ _ _).trans ?_
    rw [varOf_leg]
    simp only [σ', Equiv.arrowCongr_apply, Function.comp_apply]
  refine (Finset.prod_congr rfl fun k _ => hk k).trans ?_
  rw [Finset.prod_mul_distrib, (rowCon J num lab).prod_comp (fun c => κ ^ J.arity c),
    Finset.prod_pow_eq_pow_sum, map_prod,
    (rowCon J num lab).prod_comp (fun c => f (∑ bits : Fin (J.arity c) → Fin 2,
      J.signature c bits * ∏ p, zeroPinKernel u (σ' (J.variableAt c p)) (bits p)))]

/-- The pinned value read on the Boolean tied edges `(1,u)` of the incidence network. -/
theorem origValue_labelledCode_tiedEdge (u : K)
    (Qt : Fin (labelledCode J num lab).right.length → Tensor 1)
    (hQ : ∀ k l, Qt k l = listTable f bitEq (J.signature (rowCon J num lab k)) l) :
    (incNet (labelledCode J num lab) (labelledCode_left_count J num lab)
        (labelledCode_right_count J num lab)).origValue Qt
          (fun _ => tiedEdge bitGroup (fun _ t => if t then f u else 1)) =
      2 ^ (∑ c, J.arity c) * f (zeroPinnedValue J u) :=
  origValue_labelledCode_zeroPin f bitEq J num lab u 2 Qt _ hQ
    (fun _ x y => tiedEdge_bit_zeroPin f bitEq u x y)

end ZeroPin

end SymPlGH.Hardness.Sorted.Cycles.Extract
