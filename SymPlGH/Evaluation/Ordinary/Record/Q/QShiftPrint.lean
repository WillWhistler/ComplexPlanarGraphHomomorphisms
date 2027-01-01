module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QShiftValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint
public import SymPlGH.Evaluation.Ordinary.Record.Q.QLocalForms

/-!
# The printed bit system with offset occurrences

See Lemma 17.27.

At the offset `1` the bit part of an atom is read at the shifted twist; its local table is the shifted table
(`shiftLocal`): the same rows and attachment row, the constant plus the fixed exponent, the linear coefficients plus
twice the attachment row (`addAtt`) and the fixed exponent negated, so that its local exponent is the old one plus twice
the attachment term plus the fixed exponent (`localExp_shiftLocal`). Printed bit data with an offset at every occurrence
(`skelShift`) at local tables of the offset codes agreeing with a bit table (`QShiftAgrees`: its rows, an attachment
row, and its local exponent plus, at the offset `1`, twice its attachment term plus the fixed exponent) give a print of
the bit system with the shifted phase, the attachment rows and the fixed exponents of the tables (`qSysPrintsShift`).
The shifted tables (`tabShift`) agree with the attachment rows of the table (`qShiftAgrees_tabShift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

/-! ## The shifted local table -/

/-- The linear coefficients plus twice an attachment row. -/
def addAtt : List (Fin 4) → List Bool → List (Fin 4)
  | l :: ls, b :: bs => (l + if b then 2 else 0) :: addAtt ls bs
  | ls, [] => ls
  | [], bs => bs.map fun b => if b then 2 else 0

/-- The linear sum of an attachment row. -/
theorem linSum_attRow : ∀ (bs : List Bool) (y : List (ZMod 2)),
    linSum (bs.map fun b => if b then (2 : Fin 4) else 0) y = evenLift (listDot bs y)
  | [], _ => by simp [linSum, listDot]
  | _ :: _, [] => by simp [linSum, listDot]
  | b :: bs, z :: y => by
    have := linSum_attRow bs y
    simp only [linSum] at this ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, this, listDot, evenLift_add']
    congr 1
    cases b <;> revert z <;> decide

/-- The linear sum of an attachment sum. -/
theorem linSum_addAtt : ∀ (ls : List (Fin 4)) (bs : List Bool) (y : List (ZMod 2)),
    linSum (addAtt ls bs) y = linSum ls y + evenLift (listDot bs y)
  | l :: ls, b :: bs, [] => by simp [addAtt, linSum, listDot]
  | l :: ls, b :: bs, z :: y => by
    have := linSum_addAtt ls bs y
    simp only [linSum] at this ⊢
    simp only [addAtt, List.zipWith_cons_cons, List.sum_cons, this, listDot, evenLift_add']
    have h : ((((l + if b then (2 : Fin 4) else 0).val : ℕ) : ZMod 4)) * z4OfF2 z =
        ((l.val : ℕ) : ZMod 4) * z4OfF2 z + evenLift (boolToF2 b * z) := by
      revert l b z; decide
    rw [h]
    ring
  | ls, [], y => by
    cases ls <;> simp [addAtt, listDot]
  | [], b :: bs, y => by
    rw [show addAtt [] (b :: bs) = (b :: bs).map fun b => if b then (2 : Fin 4) else 0 from rfl, linSum_attRow]
    simp [linSum]

/-- **The shifted local table** (Lemma 17.27, Clifford summands): the same rows and attachment row, the constant plus
the fixed exponent, the linear coefficients plus twice the attachment row and the fixed exponent negated. -/
def shiftLocal (t : QLocal) : QLocal :=
  (t.1, t.2.1, t.2.2.1 + t.2.2.2.2.2, addAtt t.2.2.2.1 t.2.1, t.2.2.2.2.1, -t.2.2.2.2.2)

/-- Addition in `Fin 4` matches addition in `ZMod 4`. -/
theorem natCast_val_add_fin4 (a b : Fin 4) :
    (((a + b).val : ℕ) : ZMod 4) = ((a.val : ℕ) : ZMod 4) + ((b.val : ℕ) : ZMod 4) := by
  revert a b; decide

/-- Shifting a local table adds the even lift of its attachment and its offset to the exponent. -/
theorem localExp_shiftLocal (t : QLocal) (y : List (ZMod 2)) :
    localExp (shiftLocal t) y = localExp t y + (evenLift (localAtt t y) + localKappa t) := by
  simp only [localExp, polyVal, shiftLocal, localAtt, localKappa, natCast_val_add_fin4]
  rw [show (List.zipWith (fun a b => ((a.val : ℕ) : ZMod 4) * z4OfF2 b) (addAtt t.2.2.2.1 t.2.1) y).sum =
    linSum (addAtt t.2.2.2.1 t.2.1) y from rfl, linSum_addAtt]
  simp only [linSum]
  ring

/-! ## Offsets of the occurrences of printed bit data -/

variable {Oc : Type}

/-- **The local tables at offset codes**: the shifted table at the offset `1`. -/
def tabShift (tab : Oc → QLocal) (os : Oc × Fin 2) : QLocal := if os.2 = 1 then shiftLocal (tab os.1) else tab os.1

/-- **Printed bit data with offsets**: the offset `cs.getD j 0` at the occurrence `j`. -/
def skelShift (cs : List (Fin 2)) (sk : QSkel Oc) : QSkel (Oc × Fin 2) :=
  (sk.1, sk.2.mapIdx fun j oi => ((oi.1, cs.getD j 0), oi.2))

variable {n : ℕ} (nb : Fin n → ℕ) {A : Type} {inp out : A → List (Fin n)} (ocOf : A → Oc)
  (e : PExpr A inp out [] []) (cs : List (Fin 2))

/-- The offset of an occurrence: the offset at its number in the order of the layers. -/
def occShift (k : POcc e) : Fin 2 := cs.getD (PExpr.occEquiv e k) 0

/-- The shifted skeleton of an expression. -/
theorem skelShift_qSkelOf : skelShift cs (qSkelOf nb ocOf e) =
    (1 + PExpr.nOut nb e, List.ofFn fun j : Fin (PExpr.occCount e) =>
      ((ocOf (PExpr.atomOf e ((PExpr.occEquiv e).symm j)), cs.getD j 0),
        portIds nb e ((PExpr.occEquiv e).symm j))) := by
  simp only [skelShift, qSkelOf, Prod.mk.injEq, true_and]
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp

variable (T : QBitTable A)

/-- **The phase with offsets**: the phase of the bit system plus, at every offset occurrence, twice its attachment term
plus its fixed exponent. -/
def qGlobalPhaseShift (κa : A → ZMod 4) (y : WireBit nb e → ZMod 2) : ZMod 4 :=
  qGlobalPhase nb e T y + ∑ k, (((occShift e cs k).val : ℕ) : ZMod 4) *
    (evenLift (locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k) y) + κa (PExpr.atomOf e k))

/-- **Local tables at offset codes agreeing with a bit table** (Lemma 17.27, Clifford summands): at both offsets the
rows of the bit table and the attachment row `attE`, and as local exponent the exponent of the bit table plus, at the
offset `1`, twice its attachment term plus the fixed exponent. -/
structure QShiftAgrees (tab2 : Oc × Fin 2 → QLocal) (attE : A → List Bool) (κa : A → ZMod 4) : Prop where
  rows : ∀ a c, (tab2 (ocOf a, c)).1 = T.rowsT a
  att : ∀ a c, (tab2 (ocOf a, c)).2.1 = attE a
  exp : ∀ a c (y : List (ZMod 2)), localExp (tab2 (ocOf a, c)) y = polyVal (T.const a) (T.lin a) (T.quad a) y +
    ((c.val : ℕ) : ZMod 4) * (evenLift (listDot (T.attT a) y) + κa a)

variable {nb ocOf e cs T} {tab : Oc → QLocal} {tab2 : Oc × Fin 2 → QLocal} {attE : A → List Bool}
  {κa : A → ZMod 4}

/-- An assignment satisfies the rows of the shifted system iff it satisfies the original rows. -/
theorem qSysOfShift_rows_iff (htab : ∀ a c, (tab2 (ocOf a, c)).1 = T.rowsT a) (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) :
    (∀ row ∈ (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e))).1.1.2,
      RowHolds (1 + PExpr.nOut nb e) row x) ↔
      x ⟨0, by omega⟩ = 1 ∧ ∀ k, ∀ r ∈ T.rowsT (PExpr.atomOf e k),
        listDot r.1 ((portIds nb e k).map fun i => varVal x (some i)) = boolToF2 r.2 := by
  rw [skelShift_qSkelOf]
  simp only [qSysOf, List.forall_mem_cons, rowHolds_pinRow, List.mem_flatMap, List.mem_ofFn, List.mem_map]
  refine and_congr Iff.rfl ⟨fun h k r hr => ?_, fun h row hrow => ?_⟩
  · have := h _ ⟨_, ⟨PExpr.occEquiv e k, rfl⟩, r, by simpa [htab] using hr, rfl⟩
    rwa [rowHolds_scatter, Equiv.symm_apply_apply] at this
  · obtain ⟨_, ⟨j, rfl⟩, r, hr, rfl⟩ := hrow
    rw [rowHolds_scatter]
    exact h _ r (by simpa [htab] using hr)

/-- **The printed phase with offsets is the phase with offsets** at the read bits, the pinned variable being one. -/
theorem termsQuad_qSysOfShift (htab : QShiftAgrees ocOf T tab2 attE κa)
    (x : Fin (1 + PExpr.nOut nb e) → ZMod 2) (hx : x ⟨0, by omega⟩ = 1) :
    termsQuad (skelTerms tab2 (skelShift cs (qSkelOf nb ocOf e)).2) x =
      qGlobalPhaseShift nb e cs T κa (qPhi nb e x) := by
  have hx' : varVal x (some 0) = 1 := by simpa [varVal] using hx
  rw [skelShift_qSkelOf, termsQuad_apply, skelTerms, sum_map_flatMap, List.map_ofFn, List.sum_ofFn,
    qGlobalPhaseShift, qGlobalPhase, ← Finset.sum_add_distrib, ← (PExpr.occEquiv e).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp]
  have h1 := localTerms_sum (tab2 (ocOf (PExpr.atomOf e ((PExpr.occEquiv e).symm j)), cs.getD j 0))
    (portIds nb e ((PExpr.occEquiv e).symm j)) x hx'
  rw [h1]
  change localExp _ _ = _
  rw [htab.exp, locForm_apply, map_closedVal_qPhi, occShift, Equiv.apply_symm_apply]

/-- The shifted bit system has one attachment per occurrence. -/
theorem qSysOfShift_atts_length :
    (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e))).2.length = PExpr.occCount e := by
  rw [skelShift_qSkelOf]; simp [qSysOf]

/-- The attachments of the shifted system. -/
theorem qSysOfShift_atts_get (j : Fin (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e))).2.length) :
    (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e))).2.get j =
      (scatter (1 + PExpr.nOut nb e) (portIds nb e ((PExpr.occEquiv e).symm (Fin.cast qSysOfShift_atts_length j)))
        (tab2 (ocOf (PExpr.atomOf e ((PExpr.occEquiv e).symm (Fin.cast qSysOfShift_atts_length j))),
          cs.getD j 0)).2.1,
       (tab2 (ocOf (PExpr.atomOf e ((PExpr.occEquiv e).symm (Fin.cast qSysOfShift_atts_length j))),
         cs.getD j 0)).2.2.2.2.2) := by
  rw [List.get_eq_getElem]
  simp only [qSysOf, List.getElem_map]
  have e1 := congrArg Prod.snd (skelShift_qSkelOf nb ocOf e cs (Oc := Oc))
  simp only [skelShift] at e1 ⊢
  simp only [e1, List.getElem_ofFn, Fin.cast]
  rfl

theorem boolToF2_decide' (c : ZMod 2) : boolToF2 (decide (c = 1)) = c := by
  revert c
  decide

/-- **The printed bit system at local tables of offset codes is a print of the bit system with the phase with
offsets** (Lemma 17.27, Clifford summands): the attachment rows are those of the tables and the fixed exponents those
of the tables at the offsets of the occurrences. -/
def qSysPrintsShift (htab : QShiftAgrees ocOf T tab2 attE κa) (κo : POcc e → ZMod 4)
    (hκ : ∀ k, localKappa (tab2 (ocOf (PExpr.atomOf e k), occShift e cs k)) = κo k) :
    QPrintsG nb e { T with attT := attE } (qGlobalPhaseShift nb e cs T κa) κo
      (qSysOf tab2 (skelShift cs (qSkelOf nb ocOf e))) where
  pin := ⟨0, by show 0 < 1 + PExpr.nOut nb e; omega⟩
  Φ := qPhi nb e
  Ψ := qPsi nb e
  hΨpin y := by simp [qPsi]
  hΦΨ := qPhi_qPsi nb e _
  hΨΦ x hx _ := qPsi_qPhi nb e x hx
  hw row hrow := by
    rw [skelShift_qSkelOf] at hrow
    simp only [qSysOf, List.mem_cons, List.mem_flatMap, List.mem_ofFn, List.mem_map] at hrow
    rcases hrow with rfl | ⟨_, ⟨j, rfl⟩, r, -, rfl⟩
    · exact length_scatter _ _
    · exact length_scatter _ _
  hrows x := (qSysOfShift_rows_iff htab.rows x).trans (and_congr Iff.rfl (global_qPhi_iff nb e T x).symm)
  C := termsPolar (skelTerms tab2 (skelShift cs (qSkelOf nb ocOf e)).2)
  Q := termsQuad (skelTerms tab2 (skelShift cs (qSkelOf nb ocOf e)).2)
  matrix := termsMatrix _ (skelTerms tab2 (skelShift cs (qSkelOf nb ocOf e)).2)
  phases := termsPhases _ (skelTerms tab2 (skelShift cs (qSkelOf nb ocOf e)).2)
  hpacket := rfl
  hmatrix i j := boolToF2_decide' _
  hphases i := ZMod.natCast_zmod_val (n := 4) _
  hQ x hx := termsQuad_qSysOfShift htab x hx
  occ := (finCongr qSysOfShift_atts_length).trans (PExpr.occEquiv e).symm
  hattLen j := by rw [qSysOfShift_atts_get]; exact length_scatter _ _
  hatt j x := by
    rw [qSysOfShift_atts_get]
    refine (rowForm_scatter (w := 1 + PExpr.nOut nb e) _ _ x).trans ?_
    rw [htab.att, locForm_apply]
    exact (congrArg (listDot _) (map_closedVal_qPhi nb e x _)).symm
  hκ j := by
    rw [qSysOfShift_atts_get]
    have := hκ ((PExpr.occEquiv e).symm (Fin.cast qSysOfShift_atts_length j))
    simp only [localKappa, occShift, Equiv.apply_symm_apply] at this
    exact this

/-- The shifted bit system prints the shifted local table at each occurrence. -/
theorem qSysPrintsShift_occ (htab : QShiftAgrees ocOf T tab2 attE κa) (κo : POcc e → ZMod 4)
    (hκ : ∀ k, localKappa (tab2 (ocOf (PExpr.atomOf e k), occShift e cs k)) = κo k) (k : POcc e) :
    (((qSysPrintsShift (nb := nb) (cs := cs) htab κo hκ).occ.symm k : Fin _) : ℕ) = PExpr.occEquiv e k := rfl

/-! ## The value from a print with offsets -/

section Value

variable {K : Type} [CommRing K] {ι : K} {P V W : Type} [Fintype P] [DecidableEq P]
  [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

variable {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} [Nontrivial K]

open Classical in
/-- **The bit value at an offset twist from the bit tables** (Lemma 17.27, Clifford summands): the phase sum of the
phase with offsets, the paths entering with the fixed exponents negated at the offset occurrences. -/
theorem bitValue_offset_of_table (hι : ι ^ 2 = -1) (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (LP : QLocalPhase ι Bt)
    (hrows : ∀ a o i, LP.rows a o i ↔ ∀ r ∈ T.rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2)
    (hatt : ∀ a o i, LP.att a o i = listDot (T.attT a) (localBits nb bx a o i))
    (hphase : ∀ a o i, LP.phase a o i = polyVal (T.const a) (T.lin a) (T.quad a) (localBits nb bx a o i))
    (pathOf : POcc e → P) (t : P → Fin 2) :
    PExpr.valueT μ Bt e (fun k => t (pathOf k) + occShift e cs k) () () =
      ∑ d ∈ Finset.univ.filter (fun d => globalMap nb e T d = globalTarget nb e T),
      fourthPhase ι (qGlobalPhaseShift nb e cs T LP.κ d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k)) p d) +
          pathKappa pathOf (fun k => shiftK (occShift e cs k) (LP.κ (PExpr.atomOf e k))) p)) := by
  rw [bitValue_of_localPhase_twist hι Bt LP e (bitWireEquiv nb bx e) (globalMap nb e T) (globalTarget nb e T)
    (hsol_of_table nb bx e T LP hrows) (qGlobalPhase nb e T) (fun x _ => hQ_of_table nb bx e T LP hphase x)
    (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k))
    (fun x k _ => hm_of_table nb bx e T LP hatt x k)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_offset_paths pathOf (fun k => locForm nb e (T.attT (PExpr.atomOf e k)) (portLocs nb e k))
    (fun k => LP.κ (PExpr.atomOf e k)) (occShift e cs) t d, qGlobalPhaseShift, add_assoc]

end Value

section Print

open SymPlGH.Statement

variable {q : ℕ} (P : Presentation q) (ι : P.K) {Pth : Type} [Fintype Pth] [DecidableEq Pth]
  {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2)} {s : QSystem}

end Print

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
