module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHubSec
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QSecTup
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistZero
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The twist at the hub of the carrier roles

See Lemma 17.27.

The hub of a split, a cup, an odd field and a line exchange is the typed `X` at the head of the output, that of a cap
and an edge the typed `X` at the head of the input, that of an odd leaf the typed `X` after the line of the input, and
that of a reader its input letter (`atomHub_coupon_out`, `atomHub_coupon_in`, `atomHub_reader_inr`). The carrier
letter of each of these roles reads the multiplicity strand of that typed `X` on one of its two indices (`carSide`).
So when the sector of a matrix part of a typed `X` is a function of the entry of its multiplicity strand (`hcX`), the
twist of every pair of matrix parts of the role is that function of the index of the carrier letter
(`split_hubSec_code`, …: the hypotheses `hsec` of the tables of the roles with `secF := carSecF`,
`secR := carSecR`). At the bit coordinates of a gauge of type Q the sector of a matrix part of a typed `X` is the
sector of the code on its multiplicity strand (`CutGaugeQ.qSecQ_eq_strandCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

/-! ## The twist read at a side of the carrier -/

section Side

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} (C : QCoordsK K) (sec : ∀ x, Fin (C.dim₀ x) → Fin 2)
  (hub : ∀ k, Fin (out k).length ⊕ Fin (inp k).length)
  {G : Type} [DecidableEq G] {kk sd : ℕ} [NeZero kk] [NeZero sd] (s : Fin n → ℕ) (gr₀ : ∀ x, Fin (C.dim₀ x) → G)
  (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin kk) (crd : G × Fin kk ↪ Fin sd) (secOfCode : Fin kk → Fin 2)

/-- **The twist at a hub on the output is read off the index of the carrier on either side** when the sector of the
hub letter is a function of the entry of the carrier strand and the positions read that strand of the output. -/
theorem hubSec_eq_code_outS {nm : ℕ} (pos : Fin nm → List (Fin sd) → List (Fin sd) → Fin kk × Fin kk) (c : Fin nm)
    (side : Bool) (k : A) (p : Fin (out k).length) (hk : hub k = Sum.inl p) (j off : ℕ)
    (hoff : strandLen s ((out k).take p) = off) (hj : j < s (out k)[(p : ℕ)])
    (hc : ∀ t : Fin (C.dim₀ (out k)[(p : ℕ)]),
      sec (out k)[(p : ℕ)] t = secOfCode (strandCodeAt s tup₀ (out k)[(p : ℕ)] t j))
    (hpos : ∀ ys xs, cond side (pos c ys xs).2 (pos c ys xs).1 = crdAt crd ys (off + j)) (a b : J₀)
    (o : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    hubSec C sec hub k a b o i = secOfPos secOfCode side
      (pos c (toListS s (out k) (tupCoordsQ s gr₀ tup₀ crd (out k) o))
        (toListS s (inp k) (tupCoordsQ s gr₀ tup₀ crd (inp k) i))) := by
  unfold hubSec secAt secOfPos
  rw [hk, hpos, ← hoff]
  exact posSec_eq_code s gr₀ tup₀ crd sec secOfCode (out k) o p p.isLt j hj hc

/-- **The twist at a hub on the input is read off the index of the carrier on either side.** -/
theorem hubSec_eq_code_inS {nm : ℕ} (pos : Fin nm → List (Fin sd) → List (Fin sd) → Fin kk × Fin kk) (c : Fin nm)
    (side : Bool) (k : A) (p : Fin (inp k).length) (hk : hub k = Sum.inr p) (j off : ℕ)
    (hoff : strandLen s ((inp k).take p) = off) (hj : j < s (inp k)[(p : ℕ)])
    (hc : ∀ t : Fin (C.dim₀ (inp k)[(p : ℕ)]),
      sec (inp k)[(p : ℕ)] t = secOfCode (strandCodeAt s tup₀ (inp k)[(p : ℕ)] t j))
    (hpos : ∀ ys xs, cond side (pos c ys xs).2 (pos c ys xs).1 = crdAt crd xs (off + j)) (a b : J₀)
    (o : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    hubSec C sec hub k a b o i = secOfPos secOfCode side
      (pos c (toListS s (out k) (tupCoordsQ s gr₀ tup₀ crd (out k) o))
        (toListS s (inp k) (tupCoordsQ s gr₀ tup₀ crd (inp k) i))) := by
  unfold hubSec secAt secOfPos
  rw [hk, hpos, ← hoff]
  exact posSec_eq_code s gr₀ tup₀ crd sec secOfCode (inp k) i p p.isLt j hj hc

end Side

/-! ## The sides of the carriers -/

section Car

variable {N L C : ℕ} {d : ℕ} {J₀ G : Type} {kk : ℕ}

/-- **The index read by a carrier letter**: the output index (`false`) of the carrier of a split and of a line
exchange, the input index (`true`) of the carrier of a cup, a cap, an edge and a reader, and on an odd field and an
odd leaf the input index at the typed `X` and the output index at its dual. -/
def carSide : Slot N L C → Bool
  | .cup _ _ | .cap _ _ | .edge _ _ | .reader _ _ => true
  | .oddF _ o _ | .leaf _ o _ => !o
  | _ => false

/-- **The sector of a slot letter at a position**: the sector of the code at the index read by the carrier. -/
def carSecF (secOfCode : Fin kk → Fin 2) (sl : Slot N L C) (_ _ _ : Fin d) (_ : J₀) (q : Fin kk × Fin kk) : Fin 2 :=
  secOfPos secOfCode (carSide sl) q

/-- **The sector of a reader letter at a position**: the sector of the code at the index read by the carrier. -/
def carSecR (secOfCode : Fin kk → Fin 2) (sl : Slot N L C) (_ : Fin d) (_ : G) (_ : J₀) (q : Fin kk × Fin kk) :
    Fin 2 :=
  secOfPos secOfCode (carSide sl) q

end Car

/-! ## The hubs of the carrier roles -/

section Hubs

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [DecidablePred (QIsX ρ)]

include hinj in
/-- The side of a coupon atom. -/
theorem atomSide_coupon (k : CompiledRole N W) (refs : TagRefs) :
    atomSide roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) =
      roleSide k := by
  simp only [atomSide, Fin.addCases_left, hinj]

include hinj in
/-- The multiplicity position of a coupon atom. -/
theorem atomM_coupon (k : CompiledRole N W) (refs : TagRefs) :
    atomM roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) = roleM k := by
  simp only [atomM, Fin.addCases_left, hinj]

include hinj in
/-- **The hub of a role on the output side** is its port at the hub position. -/
theorem atomHub_coupon_out (k : CompiledRole N W) (refs : TagRefs) (hs : roleSide k = true)
    (hm : roleM k < ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length) :
    atomHub ρ roleOf hcoup (Fin.castAdd T.letters (ρ.coupon k), refs) = Sum.inl ⟨roleM k, hm⟩ := by
  unfold atomHub hubPos
  have h : atomSide roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) = true ∧
      atomM roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) <
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [atomSide_coupon ρ roleOf hinj, atomM_coupon ρ roleOf hinj]
    exact ⟨hs, hm⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 2
  exact atomM_coupon ρ roleOf hinj k refs

include hinj in
/-- **The hub of a role on the input side** is its port at the hub position. -/
theorem atomHub_coupon_in (k : CompiledRole N W) (refs : TagRefs) (hs : roleSide k = false)
    (hm : roleM k < ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length) :
    atomHub ρ roleOf hcoup (Fin.castAdd T.letters (ρ.coupon k), refs) = Sum.inr ⟨roleM k, hm⟩ := by
  unfold atomHub hubPos
  have h1 : ¬ (atomSide roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) =
      true ∧ atomM roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) <
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length) := by
    rw [atomSide_coupon ρ roleOf hinj, hs]
    simp
  have h2 : atomSide roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) = false ∧
      atomM roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) : RefAtom (withReaders T.signature)) <
        ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [atomSide_coupon ρ roleOf hinj, atomM_coupon ρ roleOf hinj]
    exact ⟨hs, hm⟩
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 2
  exact atomM_coupon ρ roleOf hinj k refs

/-- **The hub of a reader** is its input letter. -/
theorem atomHub_reader_inr (x : Fin T.letters) (refs : TagRefs) :
    atomHub ρ roleOf hcoup (Fin.natAdd T.signature.coupons x, refs) =
      Sum.inr ⟨0, by rw [withReaders_input_reader]; exact Nat.one_pos⟩ := by
  unfold atomHub hubPos
  have hs : atomSide roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) = false :=
    by simp only [atomSide, Fin.addCases_right]
  have hm : atomM roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) = 0 := by
    simp only [atomM, Fin.addCases_right]
  have h1 : ¬ (atomSide roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) =
      true ∧ atomM roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) <
        ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)).length) := by
    rw [hs]
    simp
  have h2 : atomSide roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) = false ∧
      atomM roleOf ((Fin.natAdd T.signature.coupons x, refs) : RefAtom (withReaders T.signature)) <
        ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)).length := by
    rw [hs, hm, withReaders_input_reader]
    exact ⟨rfl, Nat.one_pos⟩
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  congr 2

end Hubs

/-! ## The twists of the carrier roles -/

section Roles

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2)
  {G : Type} [Monoid G] [DecidableEq G] {kk sd : ℕ} [NeZero kk] [NeZero sd] (gr₀ : ∀ x, Fin (C.dim₀ x) → G)
  (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (sOf ρ x) → Fin kk) (crd : G × Fin kk ↪ Fin sd) (secOfCode : Fin kk → Fin 2)
  (hcX : ∀ (b : Bool) (t : Fin (C.dim₀ (ρ.letter (.odd b)))),
    sec (ρ.letter (.odd b)) t = secOfCode (strandCodeAt (sOf ρ) tup₀ (ρ.letter (.odd b)) t (multIdx b)))

open scoped Notation.SO_strands

/-- The multiplicity index of an odd letter is below its number of strands. -/
theorem multIdx_lt_sOf (b : Bool) : multIdx b < sOf ρ (ρ.letter (.odd b)) := by
  rw [sOf_odd ρ]
  cases b <;> decide

include hcX in
/-- The sectors at an odd letter. -/
theorem hcX_at {x : Fin T.letters} (b : Bool) (hx : x = ρ.letter (.odd b)) :
    ∀ t : Fin (C.dim₀ x), sec x t = secOfCode (strandCodeAt (sOf ρ) tup₀ x t (multIdx b)) := by
  subst hx
  exact hcX b

include hinj hcX in
/-- **The twist of a split is the sector of the output index of its carrier.** -/
theorem split_hubSec_code (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) a c o i =
      secOfPos secOfCode false (splitPos crd (if b then 2 else 1) (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.split (N := N) (W := W) b) <
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))).length := by
    rw [split_output ρ]; simp [roleM]
  have hx : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b))))[roleM
      (CompiledRole.split (N := N) (W := W) b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (split_output ρ _)]; rfl
  refine hubSec_eq_code_outS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (splitPos crd)
    (if b then 2 else 1) false (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) ⟨_, hm⟩
    (atomHub_coupon_out ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [splitPos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of a cup is the sector of the input index of its carrier.** -/
theorem cup_hubSec_code (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) a c o i =
      secOfPos secOfCode true (cupPos crd (if b then 3 else 2) (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.cup (N := N) (W := W) b) <
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))).length := by
    rw [cup_output ρ]; simp [roleM]
  have hx : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))[roleM
      (CompiledRole.cup (N := N) (W := W) b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (cup_output ρ _)]; rfl
  refine hubSec_eq_code_outS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (cupPos crd)
    (if b then 3 else 2) true (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) ⟨_, hm⟩
    (atomHub_coupon_out ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [cupPos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of a cap is the sector of the input index of its carrier.** -/
theorem cap_hubSec_code (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) a c o i =
      secOfPos secOfCode true (capPos crd (if b then 1 else 2) (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.cap (N := N) (W := W) b) <
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))).length := by
    rw [cap_input ρ]; simp [roleM]
  have hx : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b))))[roleM
      (CompiledRole.cap (N := N) (W := W) b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (cap_input ρ _)]; rfl
  refine hubSec_eq_code_inS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (capPos crd)
    (if b then 1 else 2) true (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) ⟨_, hm⟩
    (atomHub_coupon_in ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [capPos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of an edge is the sector of the input index of its carrier.** -/
theorem edge_hubSec_code (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) a c o i =
      secOfPos secOfCode true (edgePos crd (if b then 2 else 1) (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.edge (N := N) (W := W) b) <
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))).length := by
    rw [edge_input ρ]; simp [roleM]
  have hx : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))[roleM
      (CompiledRole.edge (N := N) (W := W) b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (edge_input ρ _)]; rfl
  refine hubSec_eq_code_inS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (edgePos crd)
    (if b then 2 else 1) true (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) ⟨_, hm⟩
    (atomHub_coupon_in ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [edgePos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of an odd field is the sector of its carrier at the index of the multiplicity strand.** -/
theorem oddField_hubSec_code (r : Fin N) (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) a c o i =
      secOfPos secOfCode (!b) (oddFieldPos crd 3 (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.oddField (N := N) (W := W) r b) <
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))).length := by
    rw [oddField_output ρ]; simp [roleM]
  have hx : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))[roleM
      (CompiledRole.oddField (N := N) (W := W) r b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (oddField_output ρ r b)]; rfl
  refine hubSec_eq_code_outS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (oddFieldPos crd)
    3 (!b) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) ⟨_, hm⟩
    (atomHub_coupon_out ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [oddFieldPos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of an odd leaf is the sector of its carrier at the index of the multiplicity strand.** -/
theorem oddLeaf_hubSec_code (r : Fin N) (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) a c o i =
      secOfPos secOfCode (!b) (oddLeafPos crd 1 (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.oddLeaf (N := N) (W := W) r b) <
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))).length := by
    rw [oddLeaf_input ρ]; simp [roleM]
  have hx : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))[roleM
      (CompiledRole.oddLeaf (N := N) (W := W) r b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (oddLeaf_input ρ r b)]; rfl
  have hoff : strandLen (sOf ρ) (((withReaders T.signature).input
      (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))).take (roleM (CompiledRole.oddLeaf (N := N) (W := W) r b))) =
        2 := by
    rw [oddLeaf_input ρ]
    simp [roleM, strandLen, sOf_line ρ]
  refine hubSec_eq_code_inS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (oddLeafPos crd)
    1 (!b) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) ⟨_, hm⟩
    (atomHub_coupon_in ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 2 hoff
    (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [oddLeafPos, multIdx]) a c o i

include hinj hcX in
/-- **The twist of a line exchange is the sector of the output index of its carrier.** -/
theorem exch_hubSec_code (ℓ : LineLetter N) (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) a c o i =
      secOfPos secOfCode false (exchPos crd (if b then 2 else 1) (SO _ o) (SO _ i)) := by
  have hm : roleM (CompiledRole.exch (N := N) (W := W) ℓ b) <
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))).length := by
    rw [exch_output ρ]; simp [roleM]
  have hx : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))[roleM
      (CompiledRole.exch (N := N) (W := W) ℓ b)] = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (exch_output ρ ℓ b)]; rfl
  refine hubSec_eq_code_outS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode (exchPos crd)
    (if b then 2 else 1) false (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) ⟨_, hm⟩
    (atomHub_coupon_out ρ roleOf hcoup hinj _ refs rfl hm) (multIdx b) 0
    (by simp [roleM, strandLen]) (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by cases b <;> simp [exchPos, multIdx]) a c o i

include hcX in
/-- **The twist of a reader of a typed `X` is the sector of the input index of its multiplicity strand.** -/
theorem reader_hubSec_code (b : Bool) (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter (.odd b))))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), refs) a c o i =
      secOfPos secOfCode true (readerPos crd (sOf ρ (ρ.letter (.odd b))) ⟨multIdx b, multIdx_lt_sOf ρ b⟩
        (SO _ o) (SO _ i)) := by
  have hx : ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter (.odd b))))[0]'(by
      rw [withReaders_input_reader]; exact Nat.one_pos) = ρ.letter (.odd b) := by
    rw [List.getElem_of_eq (withReaders_input_reader _ _)]; rfl
  refine hubSec_eq_code_inS C sec (atomHub ρ roleOf hcoup) (sOf ρ) gr₀ tup₀ crd secOfCode
    (readerPos crd (sOf ρ (ρ.letter (.odd b)))) ⟨multIdx b, multIdx_lt_sOf ρ b⟩ true _ _
    (atomHub_reader_inr ρ roleOf hcoup _ refs) (multIdx b) 0 (by simp [strandLen])
    (by rw [hx]; exact multIdx_lt_sOf ρ b) (hcX_at ρ C sec tup₀ secOfCode hcX b hx)
    (fun ys xs => by simp [readerPos]) a c o i

/-- **The twist of a reader of a letter other than a typed `X` is zero** where the sectors vanish off the typed `X`. -/
theorem reader_hubSec_zero (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0) (x : Fin T.letters) (hx : ¬ QIsX ρ x)
    (refs : TagRefs) (a c : J₀)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    hubSec C sec (atomHub ρ roleOf hcoup) (Fin.natAdd T.signature.coupons x, refs) a c o i = 0 := by
  refine hubSec_eq_zero (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1) C sec
    (atomHub ρ roleOf hcoup) (Fin.natAdd T.signature.coupons x, refs) a c (fun y hy t => hsec0 y t ?_) o i
  rw [withReaders_output_reader, withReaders_input_reader] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
  rw [hy]
  exact hx

end Roles

/-! ## The sector of a matrix part of a typed `X` at the bit coordinates of a gauge -/

open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Gauge

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
  (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open Classical in
/-- **The sector of a matrix part of a typed `X` is the sector of the code on its multiplicity strand** (the
hypothesis `hcX` of the twists of the carrier roles), when the sector part of a multiplicity number keeps its
sector. -/
theorem qSecQ_eq_strandCode (hsecRest : ∀ k, Mq.sec (rest k) = Mq.sec k) (b : Bool)
    (t : Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (ρ.letter (.odd b)))) :
    hQ.qSecQ ρ σ' hlA2 hlX2 hσ (ρ.letter (.odd b)) t =
      qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq)
        (strandCodeAt (sOf ρ) (hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).tup₀
          (ρ.letter (.odd b)) t (multIdx b)) := by
  unfold strandCodeAt
  rw [dite_eq_left_of_eq_true (eq_true (multIdx_lt_sOf ρ b))]
  unfold qSecQ
  exact (hQ.qSecCode_tupT ρ σ' g₀ m₀ rest hσ hsecRest b _ (by unfold togRep; exact Subtype.property _)
    ⟨multIdx b, multIdx_lt_sOf ρ b⟩ rfl).symm

end CutGaugeQ

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
