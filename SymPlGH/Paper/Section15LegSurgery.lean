module

public import SymPlGH.Paper.Section15LegRelay
public import SymPlGH.Problem.Marked.MarkedDihedralBoundary

/-!
# Terminals carrying weights become inner vertices

The surgery in the proof of Lemma 15.6(a). Let a terminal of an ordered gadget carry weights,
and let `d` be the degree of its leg: the degree of the terminal less the grades of its
weights, modulo the order of its side. Choose `m ∈ {1, …, T}` with `m ≡ d` modulo the period
`T`, and glue to the terminal the bundle piece of `Section15LegRelay` with `m` bundles. The old
terminal becomes an inner vertex whose list of weights is admissible, the new terminal carries
no weights and has degree `m`, and the value of the gadget is multiplied by the nonzero
constant of the bundle identity to the power `m`. The other terminals keep their weights and
their legs.

The piece is glued at the last terminal (`exists_glue_last`); turning the cut by one terminal
(`HasOrderedBoundary.rotate_fin`) brings each terminal to the last place in turn, and after a
full turn every terminal has been replaced (`exists_unmarked_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegRelay

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The terminal `i` carries no weights. -/
def PortBare {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word) (i : Fin n) : Prop :=
  Sum.elim G.input.leftMarks (fun _ => []) (G.ports i) = [] ∧
    Sum.elim (fun _ => []) G.input.rightMarks (G.ports i) = []

variable {R}

theorem unmarked_of_portBare {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (bare : ∀ i, PortBare R G i) : G.UnmarkedTerminals := by
  constructor
  · rintro v ⟨i, hi⟩
    have := (bare i).1
    rwa [hi] at this
  · rintro v ⟨i, hi⟩
    have := (bare i).2
    rwa [hi] at this

theorem portBare_cast {n : ℕ} {w w' : Fin n → Bool} (same : w = w') (G : ResidueBoundaryGadget R w)
    (i : Fin n) : PortBare R (same ▸ G : ResidueBoundaryGadget R w') i ↔ PortBare R G i := by
  subst same
  rfl

theorem tensor_eq_zero_of_side {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (pins : Fin n → Fin l ⊕ Fin r) (i : Fin n) (wrong : shoreSide (pins i) ≠ word i) :
    G.tensor pins = 0 := by
  unfold tensor
  rw [ite_eq_right_iff.mpr]
  intro all
  exact (wrong (all i)).elim

/-- The number of bundles for a leg of degree `d`: the number in `{1, …, T}` congruent to `d`. -/
def bundleCount (T d : ℕ) : ℕ := (d + T - 1) % T + 1

theorem bundleCount_pos (T d : ℕ) : 0 < bundleCount T d := Nat.succ_pos _

theorem bundleCount_cast {T : ℕ} (one : 1 ≤ T) (d o : ℕ) (divides : o ∣ T) :
    ((bundleCount T d : ℕ) : ZMod o) = d := by
  have reduce : (((d + T - 1) % T : ℕ) : ZMod o) = ((d + T - 1 : ℕ) : ZMod o) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ T).of_dvd divides)
  have shift : d + T - 1 + 1 = d + T := by omega
  have period : (T : ZMod o) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  calc ((bundleCount T d : ℕ) : ZMod o) = (((d + T - 1) % T : ℕ) : ZMod o) + 1 := by
        simp [bundleCount]
    _ = ((d + T - 1 + 1 : ℕ) : ZMod o) := by rw [reduce]; push_cast; ring
    _ = d := by rw [shift]; push_cast; rw [period, add_zero]

theorem neutral_currentAt_sub (side : Bool) (k k' : ℕ) (left : (k : ZMod R.leftOrder) = k')
    (right : (k : ZMod R.rightOrder) = k') :
    R.CurrentNeutral side (R.currentAt k [] [] - R.currentAt k' [] []) := by
  cases side <;> simp [ResiduePalette.CurrentNeutral, ResiduePalette.currentAt, left, right]

set_option backward.isDefEq.respectTransparency false in
/-- **Gluing the bundle piece at the last terminal.** If the leg of the last terminal of `G`
has degree `d`, gluing the bundle piece with `bundleCount T d` bundles gives a gadget with
the same word whose value is the constant of the side to that power times the value of `G`;
its last terminal carries no weights and still has a leg of degree `d`, and every other
terminal keeps its leg and its weights. -/
theorem exists_glue_last {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (I : BundleIdentity P T)
    {a : ℕ} {u : Fin (a + 1) → Bool} (G : ResidueBoundaryGadget R u) (d : ℕ)
    (leg : R.CurrentNeutral (u (Fin.natAdd a 0))
      (G.portCurrent (Fin.natAdd a 0) - R.currentAt d [] [])) :
    ∃ J : ResidueBoundaryGadget R u,
      (∀ pins, J.tensor pins = I.scale (u (Fin.natAdd a 0)) ^ bundleCount T d * G.tensor pins) ∧
      (∀ j : Fin a, J.portCurrent (Fin.castAdd 1 j) = G.portCurrent (Fin.castAdd 1 j)) ∧
      R.CurrentNeutral (u (Fin.natAdd a 0)) (J.portCurrent (Fin.natAdd a 0) - R.currentAt d [] []) ∧
      PortBare R J (Fin.natAdd a 0) ∧
      ∀ j : Fin a, PortBare R J (Fin.castAdd 1 j) ↔ PortBare R G (Fin.castAdd 1 j) := by
  let side := u (Fin.natAdd a 0)
  let m := bundleCount T d
  let H := relay R divides one side m
  have matched : ∀ j : Fin 1, u (Fin.natAdd a j) = relayWord side m (Fin.natAdd 1 j) := by
    intro j
    rw [relayWord_apply, Subsingleton.elim j 0]
  have Hcurrent := relay_current R divides one side m
  have mL := bundleCount_cast one d R.leftOrder divides.1
  have mR := bundleCount_cast one d R.rightOrder divides.2
  have law : G.MarkedSeamLaw H := by
    apply G.markedSeamLaw_of_portCurrents H
    intro j
    rw [Subsingleton.elim j 0]
    change R.CurrentNeutral side (G.portCurrent (Fin.natAdd a 0) + H.portCurrent (Fin.natAdd 1 0))
    rw [Hcurrent]
    change R.CurrentNeutral side (G.portCurrent (Fin.natAdd a 0) + R.currentAt (m * (T - 1)) [] [])
    have TL : (T : ZMod R.leftOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides.1
    have TR : (T : ZMod R.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides.2
    have leg' := leg
    change R.CurrentNeutral side _ at leg'
    cases hs : side
    · rw [hs] at leg'
      simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ite_false, ResiduePalette.currentAt,
        List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero, Prod.fst_sub, Prod.fst_add] at leg' ⊢
      rw [Nat.cast_mul, Nat.cast_sub one, TL, Nat.cast_one]
      change (m : ZMod R.leftOrder) = d at mL
      linear_combination leg' - mL
    · rw [hs] at leg'
      simp only [ResiduePalette.CurrentNeutral, ite_true, ResiduePalette.currentAt,
        List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero, Prod.snd_sub, Prod.snd_add] at leg' ⊢
      rw [Nat.cast_mul, Nat.cast_sub one, TR, Nat.cast_one]
      change (m : ZMod R.rightOrder) = d at mR
      linear_combination leg' - mR
  let J := G.joinMarkedSeam H matched law
  have word : boundarySeamWord u (relayWord side m) = u := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [boundarySeamWord]
    · rw [Subsingleton.elim j 0]
      simp only [boundarySeamWord, Fin.append_right, relayWord_apply]
      rfl
  refine ⟨word ▸ J, ?_, ?_, ?_, ?_, ?_⟩
  · intro pins
    rw [castMarkedWord_tensor, joinMarkedSeam_tensor]
    unfold boundarySeamContraction
    have last : (fun j : Fin 1 => pins (Fin.natAdd a j.rev)) = fun _ => pins (Fin.natAdd a 0) := by
      funext j
      rw [Subsingleton.elim j.rev 0]
    have single (z : Fin 1 → Fin l ⊕ Fin r) : z = fun _ => z 0 := by
      funext j
      rw [Subsingleton.elim j 0]
    rw [last]
    have read (z : Fin 1 → Fin l ⊕ Fin r) :
        H.tensor (Fin.append (fun _ => pins (Fin.natAdd a 0)) z) =
          if pins (Fin.natAdd a 0) = z 0 ∧ shoreSide (pins (Fin.natAdd a 0)) = side then
            I.scale side ^ m else 0 := by
      rw [single z]
      exact relay_tensor R divides one I side (bundleCount_pos T d) _ _
    simp only [read]
    rw [Fintype.sum_eq_single (fun _ => pins (Fin.natAdd a 0))]
    · have whole : Fin.append (fun i : Fin a => pins (Fin.castAdd 1 i)) (fun _ : Fin 1 => pins (Fin.natAdd a 0)) =
          pins := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]
        · rw [Fin.append_right, Subsingleton.elim j 0]
      rw [whole]
      by_cases typed : shoreSide (pins (Fin.natAdd a 0)) = side
      · simp only [typed, and_true, ite_true]
        exact mul_comm _ _
      · simp only [typed, and_false, ite_false, mul_zero]
        rw [tensor_eq_zero_of_side G pins (Fin.natAdd a 0) typed, mul_zero]
    · intro z ne
      have : pins (Fin.natAdd a 0) ≠ z 0 := fun eq => ne (by rw [single z, ← eq])
      simp [this]
  · intro j
    rw [castMarkedWord_current, joinMarkedSeam_portCurrent]
    simp [boundarySeamWord]
  · rw [castMarkedWord_current, joinMarkedSeam_portCurrent]
    simp only [boundarySeamWord, Fin.append_right, Fin.rev_zero]
    rw [show (Fin.castAdd 1 (Fin.last 0) : Fin (1 + 1)) = 0 from rfl, Hcurrent]
    exact neutral_currentAt_sub _ m d mL mR
  · rw [portBare_cast]
    obtain ⟨_, left, right⟩ := G.joinMarkedSeam_keptRight H matched law 0
    have bare := relay_unmarked R divides one side m
    refine ⟨?_, ?_⟩
    · have h := left.trans bare.1
      simpa only [seamPieceLeftRows, seamPieceNumber_shared, Fin.rev_zero] using h
    · have h := right.trans bare.2
      simpa only [seamPieceRightRows, seamPieceNumber_shared, Fin.rev_zero] using h
  · intro j
    rw [portBare_cast]
    obtain ⟨_, left, right⟩ := G.joinMarkedSeam_keptLeft H matched law j
    simp only [seamPieceLeftRows, seamPieceRightRows, seamPieceNumber_kept] at left right
    exact Iff.of_eq (congrArg₂ (fun x y => x = [] ∧ y = []) left right)

/-- Turn the cut by one terminal: the terminal `i + 1` becomes the terminal `i`. -/
def turnCut {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u) :
    ResidueBoundaryGadget R (u ∘ finRotate n) :=
  G.reindexMarkedPorts (finRotate n) G.ordered.rotate_fin

theorem turnCut_tensor {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u)
    (pins : Fin n → Fin l ⊕ Fin r) : (turnCut G).tensor pins = G.tensor (pins ∘ (finRotate n).symm) :=
  G.reindexMarkedPorts_tensor _ _ _

theorem turnCut_current {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u) (i : Fin n) :
    (turnCut G).portCurrent i = G.portCurrent (finRotate n i) := rfl

theorem turnCut_portBare {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u) (i : Fin n) :
    PortBare R (turnCut G) i ↔ PortBare R G (finRotate n i) := Iff.rfl

/-- The legs of all terminals have the degrees `d`. -/
def LegsAt {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u) (d : Fin n → ℕ) : Prop :=
  ∀ j, R.CurrentNeutral (u j) (G.portCurrent j - R.currentAt (d j) [] [])

theorem legsAt_cast {n : ℕ} {w w' : Fin n → Bool} (same : w = w') (G : ResidueBoundaryGadget R w)
    (d : Fin n → ℕ) : LegsAt (same ▸ G : ResidueBoundaryGadget R w') d ↔ LegsAt G d := by
  subst same
  rfl

/-- One step: turn the cut, then replace the new last terminal. -/
theorem exists_step {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (I : BundleIdentity P T)
    {a : ℕ} {u : Fin (a + 1) → Bool} (G : ResidueBoundaryGadget R u) (d : Fin (a + 1) → ℕ)
    (legs : LegsAt G d) :
    ∃ H : ResidueBoundaryGadget R (u ∘ finRotate (a + 1)),
      (∃ c : P.field.K, c ≠ 0 ∧ ∀ pins, H.tensor pins = c * G.tensor (pins ∘ (finRotate (a + 1)).symm)) ∧
      LegsAt H (d ∘ finRotate (a + 1)) ∧ PortBare R H (Fin.natAdd a 0) ∧
      ∀ j : Fin a, PortBare R H (Fin.castAdd 1 j) ↔ PortBare R G (finRotate (a + 1) (Fin.castAdd 1 j)) := by
  let G' := turnCut G
  obtain ⟨J, tensor, kept, lastLeg, lastBare, keptBare⟩ :=
    exists_glue_last divides one I G' (d (finRotate (a + 1) (Fin.natAdd a 0))) (by
      rw [turnCut_current]
      exact legs _)
  refine ⟨J, ⟨_, pow_ne_zero _ (I.scale_ne _), fun pins => by rw [tensor, turnCut_tensor]⟩, ?_, lastBare,
    fun j => (keptBare j).trans (turnCut_portBare G _)⟩
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [kept, turnCut_current]
    exact legs _
  · rw [Subsingleton.elim i 0]
    exact lastLeg

theorem finRotate_pow_succ_word {n : ℕ} {α : Type} (u : Fin n → α) (k : ℕ) :
    (u ∘ ⇑((finRotate n) ^ k)) ∘ ⇑(finRotate n) = u ∘ ⇑((finRotate n) ^ (k + 1)) := by
  rw [pow_succ, Equiv.Perm.coe_mul]
  rfl

/-- After `k` steps, the last `k` terminals carry no weights. -/
theorem exists_steps {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (I : BundleIdentity P T)
    {a : ℕ} {u : Fin (a + 1) → Bool} (G : ResidueBoundaryGadget R u) (d : Fin (a + 1) → ℕ)
    (legs : LegsAt G d) (k : ℕ) :
    ∃ H : ResidueBoundaryGadget R (u ∘ ⇑((finRotate (a + 1)) ^ k)),
      (∃ c : P.field.K, c ≠ 0 ∧
        ∀ pins, H.tensor pins = c * G.tensor (pins ∘ ⇑((finRotate (a + 1)) ^ k)⁻¹)) ∧
      LegsAt H (d ∘ ⇑((finRotate (a + 1)) ^ k)) ∧ ∀ j : Fin (a + 1), a + 1 ≤ j.val + k → PortBare R H j := by
  induction k with
  | zero =>
    refine ⟨G, ⟨1, one_ne_zero, fun pins => (one_mul _).symm⟩, legs, fun j hj => ?_⟩
    have := j.isLt
    omega
  | succ k ih =>
    obtain ⟨H, ⟨c, cne, tensor⟩, legsH, bareH⟩ := ih
    obtain ⟨H', ⟨c', cne', tensor'⟩, legsH', lastBare, keptBare⟩ := exists_step divides one I H _ legsH
    have word := finRotate_pow_succ_word u k
    refine ⟨word ▸ H', ⟨c' * c, mul_ne_zero cne' cne, fun pins => ?_⟩, ?_, fun j hj => ?_⟩
    · refine (castMarkedWord_tensor word H' pins).trans ?_
      rw [tensor', tensor, mul_assoc]
      congr 2
      rw [pow_succ, mul_inv_rev, Equiv.Perm.coe_mul]
      rfl
    · refine (legsAt_cast word H' _).mpr ?_
      have dword := finRotate_pow_succ_word d k
      rw [← dword]
      exact legsH'
    · refine (portBare_cast word H' j).mpr ?_
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · change PortBare R H' (Fin.castAdd 1 i)
        rw [keptBare]
        apply bareH
        rw [show (Fin.castAdd 1 i : Fin (a + 1)) = Fin.castSucc i from rfl,
          coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
        simp only [Fin.val_castSucc] at hj ⊢
        omega
      · exact lastBare

theorem finRotate_pow_self (a : ℕ) : (finRotate (a + 1)) ^ (a + 1) = 1 := by
  have once (x : Fin (a + 1)) : (finRotate (a + 1) x).val = (x.val + 1) % (a + 1) := by
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp
    · have : x.val < a := by
        have := x.isLt
        have : x.val ≠ a := fun e => h (Fin.ext e)
        omega
      rw [Nat.mod_eq_of_lt (by omega)]
  have step : ∀ (k : ℕ) (i : Fin (a + 1)), (((finRotate (a + 1)) ^ k) i).val = (i.val + k) % (a + 1) := by
    intro k
    induction k with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, once, ih, Nat.mod_add_mod, Nat.add_assoc]
  ext i
  rw [step, Equiv.Perm.coe_one, id]
  rw [show i.val + (a + 1) = i.val + 1 * (a + 1) by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt i.isLt]

/-- **Every weighted terminal replaced.** An ordered gadget whose terminals have legs of the
degrees `d` is, up to a nonzero factor, an ordered gadget with the same word, terminals
without weights and legs of the same degrees. -/
theorem exists_unmarked_of_legs {T : ℕ} (divides : SideDivides R T) (one : 1 ≤ T) (I : BundleIdentity P T)
    {n : ℕ} {u : Fin n → Bool} (G : ResidueBoundaryGadget R u) (d : Fin n → ℕ) (legs : LegsAt G d) :
    ∃ F : ResidueBoundaryGadget R u, F.UnmarkedTerminals ∧ LegsAt F d ∧
      ∃ c : P.field.K, c ≠ 0 ∧ F.tensor = c • G.tensor := by
  cases n with
  | zero =>
    exact ⟨G, unmarked_of_portBare G (fun i => i.elim0), legs, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ a =>
    obtain ⟨H, ⟨c, cne, tensor⟩, legsH, bare⟩ := exists_steps divides one I G d legs (a + 1)
    have full := finRotate_pow_self a
    have word : u ∘ ⇑((finRotate (a + 1)) ^ (a + 1)) = u := by rw [full]; rfl
    have degrees : d ∘ ⇑((finRotate (a + 1)) ^ (a + 1)) = d := by rw [full]; rfl
    refine ⟨word ▸ H, unmarked_of_portBare _ (fun i => (portBare_cast word H i).mpr (bare i (by omega))),
      (legsAt_cast word H d).mpr (degrees ▸ legsH), c, cne, ?_⟩
    funext pins
    rw [Pi.smul_apply, smul_eq_mul]
    refine (castMarkedWord_tensor word H pins).trans ?_
    rw [tensor, full, inv_one]
    rfl

end SymPlGH.TwoSorted.LegRelay
