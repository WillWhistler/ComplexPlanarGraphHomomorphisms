module

public import SymPlGH.Even.Direct.Lifted.LiftedElimLift
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst

/-!
# Readings of the variables at the lifts

Lemma 14.34, read at the lifts. Every variable of an
expression read at a right lift `ρ` has a lift (`varLiftsL`): a composite gives both arms the lift `ρ`, a tensor
product gives its first arm the left lift of the output of the second. The rotations and caps of the elimination add
no variable, and the variables of the rotated node sit at the left lift of the rotated port (`varLiftsL_rotNode`), those
of a capped node at the lift of the cap (`varLiftsL_capNode`).

A reading of the variables at the lifts (`VarReadsL`) asks a condition `B` of every variable at its lift, kind, leaf
value and code; a carried position at the lifts (`VarCarriedL`) asks a condition `C` of the carried variable at its
lift, kind and slot. Both pass to the parts of rotations, caps and tensor products at their lifts, as `StepHypsL` asks
(`varReadsL_rot`, `varReadsL_cap`, `varReadsL_tensor`, `varCarriedL_rot`, `varCarriedL_cap`, `varCarriedL_tensorL`,
`varCarriedL_tensorR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section VarLifts

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (outP : CExpr S → H)

/-- **The lifts of the variables of an expression read at a right lift** (Lemma 14.34). -/
def varLiftsL : H → CExpr S → List H
  | ρ, .comp f g => varLiftsL ρ f ++ varLiftsL ρ g
  | ρ, .tensor f g => varLiftsL (permLift (outP g) ρ) f ++ varLiftsL ρ g
  | ρ, c => List.replicate (CExpr.varKinds c).length ρ

/-- There is one variable lift per variable. -/
theorem length_varLiftsL : ∀ (ρ : H) (c : CExpr S), (varLiftsL outP ρ c).length = nVars c
  | ρ, .comp f g => by
      simp only [varLiftsL, List.length_append, length_varLiftsL _ f, length_varLiftsL _ g, nVars, CExpr.varKinds]
  | ρ, .tensor f g => by
      simp only [varLiftsL, List.length_append, length_varLiftsL _ f, length_varLiftsL _ g, nVars, CExpr.varKinds]
  | _, .occ _ => by simp [varLiftsL]
  | _, .read _ => by simp [varLiftsL]
  | _, .select _ => by simp [varLiftsL]
  | _, .table _ _ _ => by simp [varLiftsL]
  | _, .identity _ => by simp [varLiftsL]
  | _, .cup _ => by simp [varLiftsL]
  | _, .cap _ => by simp [varLiftsL]

/-- An identity row has no variable lifts. -/
theorem varLiftsL_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ (ρ : H) (row : List (ℕ × Bool)),
    varLiftsL outP ρ (idRow (S := S) e0 addr row) = []
  | _, [] => by simp [varLiftsL, idRow, CExpr.varKinds]
  | ρ, _ :: row => by
      simp only [idRow, varLiftsL, varLiftsL_idRow e0 addr _ row, List.append_nil]
      simp [CExpr.varKinds]

/-- **The variables of a rotated node sit at the left lift of the rotated port.** -/
theorem varLiftsL_rotNode (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    varLiftsL outP ρ (rotNode e0 addr p row c) = varLiftsL outP (permLift (outP (.identity (portAt addr p))) ρ) c := by
  simp only [rotNode, rotateExpr, varLiftsL, varLiftsL_idRow]
  simp [CExpr.varKinds]

/-- **The variables of a capped node sit at the lift of the cap.** -/
theorem varLiftsL_capNode (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr S) :
    varLiftsL outP ρ (capNode e0 addr p row c) = varLiftsL outP ρ c := by
  simp only [capNode, varLiftsL, varLiftsL_idRow]
  simp [CExpr.varKinds]

end VarLifts

section VarReadsL

variable {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H) {M : Type} {d : ℕ}
  (B : H → Option (Fin R₀.letters) → M → Fin d → Prop)
  (C : H → Option (Fin R₀.letters) → ℕ → (ℕ × ℕ × Bool) → M → Prop)

/-- **A reading of the variables at the lifts**: one code per variable, and at every variable the condition `B` of its
lift, its kind, its leaf value and its code. -/
def VarReadsL (ρ : H) (leaf : ℕ → M) (c : CExpr R₀.signature) (y : List (Fin d)) : Prop :=
  y.length = nVars c ∧ ∀ (i : ℕ) (k : Option (Fin R₀.letters)) (l : H) (v : Fin d), (CExpr.varKinds c)[i]? = some k →
    (varLiftsL outP ρ c)[i]? = some l → y[i]? = some v → B l k (leaf i) v

/-- **A position carried at the lifts**: the condition `C` of the lift, the kind and the slot of the carried
variable. -/
def VarCarriedL (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (g : M) : Prop :=
  ∃ (k : Option (Fin R₀.letters)) (l : H), (CExpr.varKinds c)[i]? = some k ∧ (varLiftsL outP ρ c)[i]? = some l ∧
    C l k (slotVal y i) t g

variable {outP B C}

/-- A reading of the variables passes to an expression with the same kinds and lifts of variables. -/
theorem varReadsL_same {ρ ρ' : H} {leaf : ℕ → M} {c c' : CExpr R₀.signature} {y : List (Fin d)}
    (hk : CExpr.varKinds c' = CExpr.varKinds c) (hl : varLiftsL outP ρ' c' = varLiftsL outP ρ c)
    (h : VarReadsL outP B ρ' leaf c' y) : VarReadsL outP B ρ leaf c (y.take (nVars c)) := by
  obtain ⟨hlen, hB⟩ := h
  refine ⟨by rw [List.length_take, hlen]; simp [nVars, hk], fun i k l v h1 h2 h3 => ?_⟩
  have hi : i < nVars c := (List.getElem?_eq_some_iff.mp h1).1
  rw [List.getElem?_take_of_lt hi] at h3
  exact hB i k l v (by rw [hk]; exact h1) (by rw [hl]; exact h2) h3

/-- Variable reads of a rotated node give those of the node with the lift of the port. -/
theorem varReadsL_rot (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (leaf : ℕ → M) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (y : List (Fin d)) (h : VarReadsL outP B ρ leaf (rotNode e0 addr p row c) y) :
    VarReadsL outP B (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c)) :=
  varReadsL_same (varKinds_rotNode e0 addr p row c) (varLiftsL_rotNode outP e0 addr ρ p row c) h

/-- Variable reads of a capped node give those of the node. -/
theorem varReadsL_cap (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (leaf : ℕ → M) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (y : List (Fin d)) (h : VarReadsL outP B ρ leaf (capNode e0 addr p row c) y) :
    VarReadsL outP B ρ leaf c (y.take (nVars c)) :=
  varReadsL_same (varKinds_capNode e0 addr p row c) (varLiftsL_capNode outP e0 addr ρ p row c) h

/-- **A reading of the variables passes to the arms of a tensor product**, the first at the left lift of the output
of the second. -/
theorem varReadsL_tensor (ρ : H) (leaf : ℕ → M) (f g : CExpr R₀.signature) (y : List (Fin d))
    (h : VarReadsL outP B ρ leaf (.tensor f g) y) :
    VarReadsL outP B (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧
      VarReadsL outP B ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f)) := by
  obtain ⟨hlen, hB⟩ := h
  have hlt : y.length = nVars f + nVars g := by rw [hlen]; simp [nVars, CExpr.varKinds]
  have hlf : (varLiftsL outP (permLift (outP g) ρ) f).length = nVars f := length_varLiftsL outP _ f
  refine ⟨⟨by rw [List.length_take, hlt]; omega, fun i k l v h1 h2 h3 => ?_⟩,
    ⟨by rw [List.length_drop, hlt]; omega, fun i k l v h1 h2 h3 => ?_⟩⟩
  · have hi : i < nVars f := (List.getElem?_eq_some_iff.mp h1).1
    rw [List.getElem?_take_of_lt hi] at h3
    exact hB i k l v (by simp [CExpr.varKinds, List.getElem?_append_left hi, h1])
      (by simp only [varLiftsL]; rw [List.getElem?_append_left (by rw [hlf]; exact hi)]; exact h2) h3
  · rw [List.getElem?_drop] at h3
    refine hB (i + nVars f) k l v ?_ ?_ (by rw [Nat.add_comm]; exact h3)
    · simp only [CExpr.varKinds]
      rw [List.getElem?_append_right (by simp [nVars]), show i + nVars f - (CExpr.varKinds f).length = i by
        simp [nVars]]
      exact h1
    · simp only [varLiftsL]
      rw [List.getElem?_append_right (by rw [hlf]; omega), hlf, Nat.add_sub_cancel]
      exact h2

/-- A carried position passes to an expression with the same kinds and lifts of variables. -/
theorem varCarriedL_same {ρ ρ' : H} {c c' : CExpr R₀.signature} {y : List (Fin d)} {t : ℕ × ℕ × Bool} {i : ℕ}
    {g : M} (hk : CExpr.varKinds c' = CExpr.varKinds c) (hl : varLiftsL outP ρ' c' = varLiftsL outP ρ c)
    (h : VarCarriedL outP C ρ' c' y t i g) : VarCarriedL outP C ρ c (y.take (nVars c)) t i g := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  rw [hk] at h1
  have hi : i < nVars c := (List.getElem?_eq_some_iff.mp h1).1
  exact ⟨k, l, h1, by rw [← hl]; exact h2, by rw [slotVal_take _ hi]; exact h3⟩

/-- Carried variables of a rotated node give those of the node with the lift of the port. -/
theorem varCarriedL_rot (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (g : M)
    (h : VarCarriedL outP C ρ (rotNode e0 addr p row c) y t i g) :
    VarCarriedL outP C (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) t i g :=
  varCarriedL_same (varKinds_rotNode e0 addr p row c) (varLiftsL_rotNode outP e0 addr ρ p row c) h

/-- Carried variables of a capped node give those of the node. -/
theorem varCarriedL_cap (e0 : ℕ) (addr : ℕ → ℕ) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (g : M)
    (h : VarCarriedL outP C ρ (capNode e0 addr p row c) y t i g) :
    VarCarriedL outP C ρ c (y.take (nVars c)) t i g :=
  varCarriedL_same (varKinds_capNode e0 addr p row c) (varLiftsL_capNode outP e0 addr ρ p row c) h

/-- Carried variables of a tensor at a left variable give those of the left factor. -/
theorem varCarriedL_tensorL (ρ : H) (f g : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (m : M)
    (hi : i < nVars f) (h : VarCarriedL outP C ρ (.tensor f g) y t i m) :
    VarCarriedL outP C (permLift (outP g) ρ) f (y.take (nVars f)) t i m := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  have hlf : (varLiftsL outP (permLift (outP g) ρ) f).length = nVars f := length_varLiftsL outP _ f
  refine ⟨k, l, ?_, ?_, by rw [slotVal_take _ hi]; exact h3⟩
  · simpa [CExpr.varKinds, List.getElem?_append_left hi] using h1
  · simp only [varLiftsL] at h2
    rwa [List.getElem?_append_left (by rw [hlf]; exact hi)] at h2

/-- Carried variables of a tensor at a right variable give those of the right factor. -/
theorem varCarriedL_tensorR (ρ : H) (f g : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (m : M)
    (h : VarCarriedL outP C ρ (.tensor f g) y t (i + nVars f) m) :
    VarCarriedL outP C ρ g (y.drop (nVars f)) t i m := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  have hlf : (varLiftsL outP (permLift (outP g) ρ) f).length = nVars f := length_varLiftsL outP _ f
  refine ⟨k, l, ?_, ?_, by rw [slotVal_drop, Nat.add_comm]; exact h3⟩
  · simp only [CExpr.varKinds] at h1
    rwa [List.getElem?_append_right (by simp [nVars]), show i + nVars f - (CExpr.varKinds f).length = i by
      simp [nVars]] at h1
  · simp only [varLiftsL] at h2
    rwa [List.getElem?_append_right (by rw [hlf]; omega), hlf, Nat.add_sub_cancel] at h2

end VarReadsL

end SymPlGH.Record.Direct
