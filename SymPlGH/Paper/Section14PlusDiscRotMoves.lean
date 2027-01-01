module

public import SymPlGH.Paper.Section14PlusDiscMovesOne
public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# The parts without occurrences of the map of a rotated form (Section 14.10, Lemma 14.47)

The identities, cups and caps of lists of ports, the transports of a current past ports and the sides of a rotation
whose transport is written out have no occurrence (`Occless`), so their occurrences read the label `1` at every tuple
(`labelsOne_of_occless`) and a letter entering them, or entering the first arm of a tensor product with such a second
arm, is moved by no move (Section14PlusDiscMovesOne).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Occless

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression without occurrences.** -/
def Occless : CExpr S → Prop
  | .occ _ => False
  | .comp f g => Occless f ∧ Occless g
  | .tensor f g => Occless f ∧ Occless g
  | _ => True

end Occless

theorem labelsOne_of_occless {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ}
    (code : RT.Perms ↪ Fin d) : ∀ (c : CExpr R₀.signature) (z : List (Fin d)), Occless c → LabelsOne code c z
  | .occ _, _, h => h.elim
  | .comp f g, _, h => ⟨labelsOne_of_occless code f _ h.1, labelsOne_of_occless code g _ h.2⟩
  | .tensor f g, _, h => ⟨labelsOne_of_occless code f _ h.1, labelsOne_of_occless code g _ h.2⟩
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .table _ _ _, _, _ => trivial

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem occless_idPorts : ∀ ps : List (ℕ × Bool), Occless (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: ps => ⟨trivial, occless_idPorts (_ :: ps)⟩

theorem occless_cupPorts : ∀ ps : List (ℕ × Bool), Occless (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: ps => ⟨trivial, trivial, occless_cupPorts (_ :: ps), trivial⟩

theorem occless_capPorts : ∀ ps : List (ℕ × Bool), Occless (Cat.capPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | p :: q :: ps => ⟨⟨occless_idPorts Cat ws _, trivial, occless_idPorts Cat ws _⟩, occless_capPorts (q :: ps)⟩

theorem occless_transB (a : ℕ × Bool) (M : ℕ) : Occless (Cat.transB ws a M) := ⟨trivial, trivial, trivial⟩

theorem occless_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), Occless (Cat.transF ws D M)
  | [], _ => trivial
  | [a], M => occless_transB Cat ws a M
  | a :: b :: L, M => ⟨⟨trivial, occless_transF (b :: L) M⟩, ⟨occless_transB Cat ws a _, occless_idPorts Cat ws _⟩⟩

/-- **A side of a rotation has no occurrence** when its given expression has none (the written transports have
none). -/
theorem occless_sideCore (D : List (ℕ × Bool)) (wires tgtWires : List Item) {x : CExpr P.R.signature}
    (hx : Occless x) : Occless (Cat.sideCore ws D wires tgtWires x) := by
  unfold PlusCatalogue.sideCore
  split
  · exact occless_idPorts Cat ws D
  · split
    · split_ifs
      · exact ⟨⟨trivial, occless_idPorts Cat ws D, trivial⟩, ⟨trivial, occless_transF Cat ws D _, trivial⟩,
          ⟨trivial, occless_idPorts Cat ws D, trivial⟩⟩
      · exact hx
    · split_ifs
      · exact ⟨⟨occless_cupPorts Cat ws D, trivial, occless_idPorts Cat ws D⟩,
          ⟨occless_idPorts Cat ws D, occless_transF Cat ws _ _, occless_idPorts Cat ws D⟩,
          ⟨occless_idPorts Cat ws D, trivial, occless_capPorts Cat ws D⟩⟩
      · exact hx
    · exact hx
  · exact hx

theorem occless_sideE (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) {x : CExpr P.R.signature}
    (hx : Occless x) : Occless (Cat.sideE ws D ok wires tgtWires x) := by
  unfold PlusCatalogue.sideE
  split
  · exact occless_sideCore Cat ws D wires tgtWires hx
  · exact hx

section Arm

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A letter entering the first arm without occurrences of a tensor product is moved by the top label of the second
arm alone** (`armMove`): the move at the entry of the identity of a port under `x ⊗ 1`, in the expansion and in the
disc. -/
theorem movesPerm_srcMoves_tensor_occless (hact : ∀ t, act t 1 = 1) (ρ : H) {f g : CExpr R₀.signature}
    (hf : Occless f) (vb : ℕ) (y : List (Fin d)) {j : ℕ} (hj : j < inLen ws f) :
    movesPerm (srcMoves T code act inProgram outP X ws ρ (.tensor f g) vb y j) =
      armMove T code act inProgram outP X ws f g ρ y vb j := by
  rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ f g vb y j hj,
    movesPerm_srcMoves_of_labelsOne hact _ f vb y j (labelsOne_of_occless code f _ hf), one_mul]

/-- A letter entering the second arm of a tensor product enters it with the moves of that arm alone. -/
theorem srcMoves_tensor_right (ρ : H) (f g : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) {j : ℕ}
    (hj : inLen ws f ≤ j) :
    srcMoves T code act inProgram outP X ws ρ (.tensor f g) vb y j =
      srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y (j - inLen ws f) := by
  simp [srcMoves, Nat.not_lt.mpr hj]

end Arm

section TopCL

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}

/-- The top label of a tensor product with a second arm without occurrences: that of the first arm at the lift past
the second. -/
theorem topCL_tensor_occlessR (hact : ∀ t, act t 1 = 1) (f g : CExpr R₀.signature) (hg : Occless g)
    (z : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.tensor f g) z ρ = topCL code act inProgram outP f (z.take (nVars f)) (permLift (outP g) ρ) := by
  simp only [topCL, topCL_eq_one_of_labelsOne hact g _ ρ (labelsOne_of_occless code g _ hg), hact, mul_one]

/-- The top label of a tensor product with a first arm without occurrences, whose input and output words have one
permutation: that of the second arm. -/
theorem topCL_tensor_occlessL (hact : ∀ t, act t 1 = 1) (hact' : ∀ g, act 1 g = g) (f g : CExpr R₀.signature)
    (hf : Occless f) (hio : inProgram f = outP f) (z : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.tensor f g) z ρ = topCL code act inProgram outP g (z.drop (nVars f)) ρ := by
  simp only [topCL, topCL_eq_one_of_labelsOne hact f _ _ (labelsOne_of_occless code f _ hf), one_mul, permTwist, hio,
    inv_mul_cancel, hact']

/-- The top label of a composite whose first arm has no occurrence: that of the second arm. -/
theorem topCL_comp_occlessL (hact : ∀ t, act t 1 = 1) (f g : CExpr R₀.signature) (hf : Occless f)
    (z : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.comp f g) z ρ = topCL code act inProgram outP g (z.drop (nVars f)) ρ := by
  simp only [topCL, topCL_eq_one_of_labelsOne hact f _ ρ (labelsOne_of_occless code f _ hf), hact, mul_one]

/-- The top label of a composite whose second arm has no occurrence: that of the first arm moved by the twist
between the two output words. -/
theorem topCL_comp_occlessR (hact : ∀ t, act t 1 = 1) (f g : CExpr R₀.signature) (hg : Occless g)
    (z : List (Fin d)) (ρ : H) :
    topCL code act inProgram outP (.comp f g) z ρ =
      act (permTwist (outP f) (outP g) ρ) (topCL code act inProgram outP f (z.take (nVars f)) ρ) := by
  simp only [topCL, topCL_eq_one_of_labelsOne hact g _ ρ (labelsOne_of_occless code g _ hg), one_mul]

end TopCL

end SymPlGH.Paper.Section14Record
