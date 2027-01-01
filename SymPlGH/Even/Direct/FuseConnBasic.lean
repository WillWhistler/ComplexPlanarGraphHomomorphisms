module

public import SymPlGH.Even.Direct.White.WhitePetalFuseOwnerLabels
public import SymPlGH.Even.Direct.RetireOwnerConn

/-!
# The strands of a recipe between its places, through its constructors

Lemma 14.23 (the strands of a recipe run through the identities, the genuine cups
and caps, the continued letters of the tables and the composites) and Lemma 14.23 (the fusion of a disk).

The strands of a recipe between two places of its source or target (`Expr.Conn`) are read through its constructors:
a composite joins along its middle word the strands of its two arms (`Expr.CompStep`, `Expr.conn_comp_iff`); a tensor
product carries the strands of its first arm and those of its second arm moved past the first
(`Expr.eqvGen_tensor_left`, `Expr.eqvGen_tensor_right`); an identity joins the two places of each letter, a genuine
cup or cap the two places of each letter of its word (`Expr.conn_identity`, `Expr.conn_cup`, `Expr.conn_cap`), and a
table of list `1` the places of a continued letter (`Expr.conn_coupon_input`). The identity of a list of words joins
each place of its source with the same place of its target (`Expr.eqvGen_idsE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A step of the strands of a composite**: a strand of the first arm or of the second arm, at their places among the
places of the composite (`0` the source of the first arm, `1` the middle word, `2` the target of the second arm). -/
abbrev CompStep := @SymPlGH.Record.Direct.Expr.CompRel

/-- Two places of a composite are connected exactly when their outer places are related by the
composite steps. -/
theorem conn_comp_iff (f g : SymPlGH.Record.Direct.Expr) (a b : Bool × ℕ) :
    Conn ws listOne tsrc (.comp f g) a b ↔ Relation.EqvGen (CompStep ws listOne tsrc f g) (compOuter a) (compOuter b) :=
  Iff.rfl

/-- A composite joins every place to itself. -/
theorem conn_comp_refl (f g : SymPlGH.Record.Direct.Expr) (a : Bool × ℕ) :
    Conn ws listOne tsrc (.comp f g) a a :=
  Relation.EqvGen.refl _

/-- Connection in a composite is transitive. -/
theorem conn_comp_trans {f g : SymPlGH.Record.Direct.Expr} {a b c : Bool × ℕ}
    (h₁ : Conn ws listOne tsrc (.comp f g) a b) (h₂ : Conn ws listOne tsrc (.comp f g) b c) :
    Conn ws listOne tsrc (.comp f g) a c :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- **The strands of a composite between its places are an equivalence.** -/
theorem eqvGen_conn_comp {f g : SymPlGH.Record.Direct.Expr} {a b : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc (.comp f g)) a b) : Conn ws listOne tsrc (.comp f g) a b := by
  induction h with
  | rel _ _ h => exact h
  | refl a => exact conn_comp_refl ws listOne tsrc f g a
  | symm _ _ _ ih => exact conn_symm ws listOne tsrc _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact conn_comp_trans ws listOne tsrc ih₁ ih₂

/-- The strands of the first arm, at its places in the composite. -/
theorem eqvGen_compFirst {f g : SymPlGH.Record.Direct.Expr} {c d : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc f) c d) :
    Relation.EqvGen (CompStep ws listOne tsrc f g) (compFirst c) (compFirst d) := by
  induction h with
  | rel c d h => exact Relation.EqvGen.rel _ _ (Or.inl ⟨c, d, h, rfl, rfl⟩)
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The strands of the second arm, at its places in the composite. -/
theorem eqvGen_compSecond {f g : SymPlGH.Record.Direct.Expr} {c d : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc g) c d) :
    Relation.EqvGen (CompStep ws listOne tsrc f g) (compSecond c) (compSecond d) := by
  induction h with
  | rel c d h => exact Relation.EqvGen.rel _ _ (Or.inr ⟨c, d, h, rfl, rfl⟩)
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A strand of the second arm between two places of its target is one of the composite.** -/
theorem conn_comp_of_second {f g : SymPlGH.Record.Direct.Expr} {a b : ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc g) (true, a) (true, b)) :
    Conn ws listOne tsrc (.comp f g) (true, a) (true, b) :=
  eqvGen_compSecond ws listOne tsrc h

/-- The strands of the first arm of a tensor product, among its places. -/
theorem eqvGen_tensor_left {f g : SymPlGH.Record.Direct.Expr} {a b : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc f) a b) : Relation.EqvGen (Conn ws listOne tsrc (.tensor f g)) a b := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (Or.inl h)
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The strands of the second arm of a tensor product, at its places moved past the first arm. -/
theorem eqvGen_tensor_right {f g : SymPlGH.Record.Direct.Expr} {a b : Bool × ℕ}
    (h : Relation.EqvGen (Conn ws listOne tsrc g) a b) :
    Relation.EqvGen (Conn ws listOne tsrc (.tensor f g)) (shiftPlace (srcLen ws f) (tgtLen ws f) a)
      (shiftPlace (srcLen ws f) (tgtLen ws f) b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, h, rfl, rfl⟩)
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **An identity joins the two places of a letter.** -/
theorem conn_identity {w i : ℕ} (hi : i < (ws.word w).length) :
    Conn ws listOne tsrc (.identity w) (false, i) (true, i) :=
  ⟨rfl, hi⟩

/-- **A genuine cup joins the two places of a letter of its word.** -/
theorem conn_cup {w i : ℕ} (hi : i < 2 * (ws.word w).length) :
    Conn ws listOne tsrc (.cup w) (true, i) (true, 2 * (ws.word w).length - 1 - i) :=
  ⟨rfl, rfl, by omega⟩

/-- **A genuine cap joins the two places of a letter of its word.** -/
theorem conn_cap {w i : ℕ} (hi : i < 2 * (ws.word w).length) :
    Conn ws listOne tsrc (.cap w) (false, i) (false, 2 * (ws.word w).length - 1 - i) :=
  ⟨rfl, rfl, by omega⟩

/-- **A table of list `1` joins a continued output to its input source.** -/
theorem conn_coupon_input {l s t j i : ℕ} (hl : listOne l = true) (hj : j < (ws.word t).length)
    (hsrc : tsrc l (ws.word s).length (ws.word t).length j = some i) (hi : i < (ws.word s).length) :
    Conn ws listOne tsrc (.coupon l s t) (true, j) (false, i) :=
  ⟨hl, Or.inl ⟨rfl, hj, i, by omega, hsrc, by simp [hi]⟩⟩

/-- The place moved past the first arm of a tensor product. -/
@[simp] theorem shiftPlace_false (ns nt i : ℕ) : shiftPlace ns nt (false, i) = (false, i + ns) := rfl

/-- Shifting a target place adds the target offset. -/
@[simp] theorem shiftPlace_true (ns nt i : ℕ) : shiftPlace ns nt (true, i) = (true, i + nt) := rfl

/-- The first place of a target place is in layer one. -/
@[simp] theorem compFirst_true (m : ℕ) : compFirst (true, m) = (1, m) := rfl

/-- The first place of a source place is in layer zero. -/
@[simp] theorem compFirst_false (m : ℕ) : compFirst (false, m) = (0, m) := rfl

/-- The second place of a target place is in layer two. -/
@[simp] theorem compSecond_true (m : ℕ) : compSecond (true, m) = (2, m) := rfl

/-- The second place of a source place is in layer one. -/
@[simp] theorem compSecond_false (m : ℕ) : compSecond (false, m) = (1, m) := rfl

/-- The outer place of a target place is in layer two. -/
@[simp] theorem compOuter_true (m : ℕ) : compOuter (true, m) = (2, m) := rfl

/-- The outer place of a source place is in layer zero. -/
@[simp] theorem compOuter_false (m : ℕ) : compOuter (false, m) = (0, m) := rfl

/-- The source length of identity expressions is the length of their concatenated words. -/
theorem srcLen_idsE (e₀ : ℕ) (empty : ws.word e₀ = []) :
    ∀ as : List ℕ, srcLen ws (idsE e₀ as) = (as.flatMap ws.word).length
  | [] => by simp [idsE, srcLen, empty]
  | a :: as => by simp [idsE, srcLen, srcLen_idsE e₀ empty as]

/-- The target length of identity expressions is the length of their concatenated words. -/
theorem tgtLen_idsE (e₀ : ℕ) (empty : ws.word e₀ = []) :
    ∀ as : List ℕ, tgtLen ws (idsE e₀ as) = (as.flatMap ws.word).length
  | [] => by simp [idsE, tgtLen, empty]
  | a :: as => by simp [idsE, tgtLen, tgtLen_idsE e₀ empty as]

/-- **The identity of a list of words joins each place of its source with the same place of its target.** -/
theorem eqvGen_idsE (e₀ : ℕ) (empty : ws.word e₀ = []) :
    ∀ (as : List ℕ) {i : ℕ}, i < (as.flatMap ws.word).length →
      Relation.EqvGen (Conn ws listOne tsrc (idsE e₀ as)) (false, i) (true, i)
  | [], i, hi => by simp at hi
  | a :: as, i, hi => by
      simp only [List.flatMap_cons, List.length_append] at hi
      by_cases h : i < (ws.word a).length
      · exact eqvGen_tensor_left ws listOne tsrc (Relation.EqvGen.rel _ _ (conn_identity ws listOne tsrc h))
      · have hr := eqvGen_tensor_right ws listOne tsrc (f := .identity a)
          (eqvGen_idsE e₀ empty as (i := i - (ws.word a).length) (by omega))
        simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen] at hr
        rwa [Nat.sub_add_cancel (by omega)] at hr

end Expr

end SymPlGH.Record.Direct
