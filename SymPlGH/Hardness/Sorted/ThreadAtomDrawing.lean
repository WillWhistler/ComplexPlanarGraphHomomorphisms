module

public import SymPlGH.Hardness.Sorted.ThreadMapNet
public import SymPlGH.Hardness.Sorted.PumpAtoms

/-!
# Thread: the threaded atoms are drawn signatures

Theorems 29.2 and 28.6. A threaded map of
the threaded gadget `G^ω` (`ThreadedMap`) gives a `SignatureDrawing` of the
compressed threaded atom, scaled by `w ^ |V|` (`|V|` the number of private
vertices of the drawing): the drawing is that of `ThreadedMap.drawing`,
the edge kinds are `K`, the reflected conjugate of `K`, the column tie and
the block tie, the ports are the four terminals in the order of the atom,
the rows lie on the shore `sh` and the parts on the other shore, and the
private weights are the phase moments of the charges.

The moments enter through three hypotheses: the moment of charge `0` is the
width `w` on both shores; the moment of an inner old row at its charge in
`G` is `w` times its row weight; the moment of a trunk at its charge in `G`
is `w` times its field. The charges of the new vertices (the empty parts
and the thread rows) are `0` (`History.part_charge`,
`History.rowCharge_thread`); the terminals `r₁, r₂` keep their charge in
`G`, and `ρ_0, ρ_h` have charge `0`.

* `drawing_of_map`: the general statement, ports in the order `π`;
* `threadedAtomCross_drawing` (crossing order `(x, t, y, b)`, `π = 1`) and
  `threadedAtomPar_drawing` (parallel order `(x, t, t', y)`,
  `π = swap 2 3`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Pump

open Finset SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread PlanarHom SymPlGH
open PlanarHom.Boolean (Cube)
open scoped ComplexConjugate

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]

/-- **The signature of an atom of the palette**: arity `4`, at the block `l`
the atom at the block `l` read at the cube colours of the four ports. -/
def atomSignature {d : ℕ} (cube : Fin d ≃ Cube e) (T : Fin k → Cycles.Tensor e) :
    SymPlGH.Statement.Signature (Fin k → ℂ) d where
  arity := 4
  table x l := T l (List.ofFn fun p => cube (x p))

/-- A signature with its table multiplied by a scalar. -/
def scaleSignature {d : ℕ} (c : ℂ) (σ : SymPlGH.Statement.Signature (Fin k → ℂ) d) :
    SymPlGH.Statement.Signature (Fin k → ℂ) d where
  arity := σ.arity
  table x l := c * σ.table x l

variable {O : OldRows ι} {h : ℕ} {H : History κ R h O.base}

/-- The private weights of a threaded map are `w` times the normalized
weights. -/
theorem weight_eq {π : Fin 4 ≃ Fin 4} (M : ThreadedMap O H π) {b : ℕ}
    (tk : Fin 4 → Fin b) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    (phaseMoment : Fin 2 → ℤ → ι → ℂ) (sh : Fin 2) (w : ℂ)
    (hm0 : ∀ s, phaseMoment s 0 = fun _ => w)
    (hrow : ∀ r : O.Inner, phaseMoment sh (rowCharge (H.N 0) r.1) = fun c => w * O.weight r.1 c)
    (htrunk : ∀ col fld es, Part.trunk col fld es ∈ H.N 0 →
      phaseMoment (1 - sh) (-(Part.trunk col fld es : Part ι κ).charge) = fun c => w * fld c)
    (hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) (v : M.W) (c : ι) :
    phaseMoment (match M.role (.inr v) with
        | .inl _ => sh
        | .inr _ => 1 - sh)
      (MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inr v)) c =
      w * wNorm O H (M.role (.inr v)) c := by
  rcases hr : M.role (.inr v) with q | i
  · have hdiv : MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inr v) =
        rowCharge (H.N h) (rowNat q) :=
      (M.net).chargeDivergence_row tk charge chK chC chT chB (.inr v) q hr
    simp only [hdiv, H.rowCharge_eq, wNorm, Sum.elim_inl]
    rcases q with r | m
    · simp only [rowW, rowNat]
      by_cases hin : r.val ≠ O.r₁ ∧ r.val ≠ O.r₂
      · rw [ite_eq_left hin, hrow ⟨r, hin⟩]
      · exfalso
        have hport : ∃ p : Fin 4, M.role (.inl p) = .inl (.inl r) := by
          by_cases h1 : r.val = O.r₁
          · refine ⟨π.symm 0, ?_⟩
            rw [M.role_port, Equiv.apply_symm_apply]
            simp [canonRow, Fin.ext_iff, h1]
          · have h2 : r.val = O.r₂ := by (first | (clear * -; tauto) | tauto)
            refine ⟨π.symm 2, ?_⟩
            rw [M.role_port, Equiv.apply_symm_apply]
            simp [canonRow, Fin.ext_iff, h2]
        obtain ⟨p, hp⟩ := hport
        rw [← hr] at hp
        cases M.role.injective hp
    · simp only [rowW, rowNat]
      rw [← H.rowCharge_eq, H.rowCharge_thread M.threaded (Nat.le_add_right _ _), hm0]
      ring
  · have hdiv : MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inr v) =
        -((H.N h)[i]).charge :=
      (M.net).chargeDivergence_part tk charge chK chC chT chB (.inr v) i hr
    simp only [hdiv, wNorm, Sum.elim_inr]
    generalize hpi : (H.N h)[i] = p
    have hpm : p ∈ H.N h := by rw [← hpi]; exact List.getElem_mem i.isLt
    rcases H.part_charge hN0 p hpm with
      ⟨col, fz, e₁, e₂, e₃, e₄, hp, hc⟩ | ⟨col, fld, es, hp, es₀, hmem, hc⟩
    · rw [hc, neg_zero, hm0, hp]
      simp [Part.fldOf]
    · rw [← hc, htrunk col fld es₀ hmem, hp]
      simp [Part.fldOf]

/-- **A threaded map draws its compressed tensor** (Lemma 29.4 and Theorem 29.2), ports
in the order `π`, scaled by `w ^ |V|`. -/
def drawing_of_map {π : Fin 4 ≃ Fin 4} (M : ThreadedMap O H π) {b d : ℕ}
    (tables : Fin b → Matrix ι ι ℂ) (tk : Fin 4 → Fin b) (htK : tables (tk 0) = K)
    (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : ι → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (period : ℕ)
    (hr₁ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₁) (hr₂ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₂)
    (phaseMoment : Fin 2 → ℤ → ι → ℂ) (sh : Fin 2) (w : ℂ)
    (hm0 : ∀ s, phaseMoment s 0 = fun _ => w)
    (hrow : ∀ r : O.Inner, phaseMoment sh (rowCharge (H.N 0) r.1) = fun c => w * O.weight r.1 c)
    (htrunk : ∀ col fld es, Part.trunk col fld es ∈ H.N 0 →
      phaseMoment (1 - sh) (-(Part.trunk col fld es : Part ι κ).charge) = fun c => w * fld c)
    (hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) (cube : Fin d ≃ Cube e)
    (tab : (Fin 4 → Fin d) → Fin k → ℂ)
    (htab : ∀ x l, tab x l = compT H
      (outerW R O (cube (x (π.symm 0))) (cube (x (π.symm 2))))
      (outerLo R O l (cube (x (π.symm 0))) (cube (x (π.symm 2))))
      (outerCl R O (cube (x (π.symm 0))) (cube (x (π.symm 2))))
      (l, cube (x (π.symm 1))) (l, cube (x (π.symm 3)))) :
    SignatureDrawing lab tag tables charge period phaseMoment cube
      (scaleSignature (w ^ Fintype.card M.W) ⟨4, tab⟩) where
  V := M.W
  E := M.Edge'
  graph := M.graph'
  drawing := M.drawing.some
  kind ε := tk (M.kind' ε)
  sort _ := s₀
  side v := match M.role v with
    | .inl _ => sh
    | .inr _ => 1 - sh
  portBalanced p := by
    have := (M.net).chargeDivergence_row tk charge chK chC chT chB (.inl p) _ (M.role_port p)
    have this' : MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inl p) =
        rowCharge (H.N h) (rowNat (canonRow O h (π p))) := this
    change (period : ℤ) ∣ MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inl p)
    rw [this', H.rowCharge_eq]
    have t0 : ∀ x, O.base ≤ x → rowCharge (H.N 0) x = 0 := fun x hx =>
      (H.rowCharge_eq x).symm.trans (H.rowCharge_thread M.threaded hx)
    generalize π p = q
    fin_cases q
    · exact hr₁
    · simp [canonRow, rowNat, t0]
    · exact hr₂
    · simp [canonRow, rowNat, t0]
  value l x := by
    have hv := (M.net).value tables tk htK htC htT htB tag s₀ htag
      (fun v => phaseMoment (match M.role (.inr v) with
        | .inl _ => sh
        | .inr _ => 1 - sh)
        (MultiGraph.chargeDivergence M.graph' (fun ε => charge (tk (M.kind' ε))) (.inr v))) w
      (weight_eq M tk charge chK chC chT chB phaseMoment sh w hm0 hrow htrunk hN0) l
      (fun q => cube (x (π.symm q)))
    refine (congrArg (w ^ Fintype.card M.W * ·) (htab x l)).trans ?_
    simp only [Equiv.symm_apply_apply] at hv
    exact hv.symm

/-- The list of a four-tuple is its four entries in order. -/
theorem ofFn_four {α : Type} (f : Fin 4 → α) : List.ofFn f = [f 0, f 1, f 2, f 3] := by
  simp [List.ofFn_succ]

/-- **The crossing threaded atom is drawn** (Theorem 29.2, `G` separated, order
`(x, t, y, b)`): `threadedAtom_eq_drawing`, crossing case. -/
def threadedAtomCross_drawing (M : ThreadedMap O H (Equiv.refl (Fin 4))) {b d : ℕ}
    (tables : Fin b → Matrix ι ι ℂ) (tk : Fin 4 → Fin b) (htK : tables (tk 0) = K)
    (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : ι → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (period : ℕ)
    (hr₁ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₁) (hr₂ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₂)
    (phaseMoment : Fin 2 → ℤ → ι → ℂ) (sh : Fin 2) (w : ℂ)
    (hm0 : ∀ s, phaseMoment s 0 = fun _ => w)
    (hrow : ∀ r : O.Inner, phaseMoment sh (rowCharge (H.N 0) r.1) = fun c => w * O.weight r.1 c)
    (htrunk : ∀ col fld es, Part.trunk col fld es ∈ H.N 0 →
      phaseMoment (1 - sh) (-(Part.trunk col fld es : Part ι κ).charge) = fun c => w * fld c)
    (hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) (cube : Fin d ≃ Cube e) :
    SignatureDrawing lab tag tables charge period phaseMoment cube
      (scaleSignature (w ^ Fintype.card M.W)
        (atomSignature cube fun l => threadedAtomCross H (outerW R O) (outerLo R O l) (outerCl R O) l)) :=
  drawing_of_map M tables tk htK htC htT htB charge chK chC chT chB tag s₀ htag period hr₁ hr₂
    phaseMoment sh w hm0 hrow htrunk hN0 cube _ fun x l => by
      rw [ofFn_four]
      rfl

/-- **The parallel threaded atom is drawn** (Theorem 29.2, `G` linked, order
`(x, t, t', y)`): `threadedAtom_eq_drawing`, parallel case. -/
def threadedAtomPar_drawing (M : ThreadedMap O H (Equiv.swap 2 3)) {b d : ℕ}
    (tables : Fin b → Matrix ι ι ℂ) (tk : Fin 4 → Fin b) (htK : tables (tk 0) = K)
    (htC : tables (tk 1) = fun i j => conj (K i j))
    (htT : tables (tk 2) = fun i j => if R.cls i = R.cls j then 1 else 0)
    (htB : tables (tk 3) = blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : ι → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (period : ℕ)
    (hr₁ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₁) (hr₂ : (period : ℤ) ∣ rowCharge (H.N 0) O.r₂)
    (phaseMoment : Fin 2 → ℤ → ι → ℂ) (sh : Fin 2) (w : ℂ)
    (hm0 : ∀ s, phaseMoment s 0 = fun _ => w)
    (hrow : ∀ r : O.Inner, phaseMoment sh (rowCharge (H.N 0) r.1) = fun c => w * O.weight r.1 c)
    (htrunk : ∀ col fld es, Part.trunk col fld es ∈ H.N 0 →
      phaseMoment (1 - sh) (-(Part.trunk col fld es : Part ι κ).charge) = fun c => w * fld c)
    (hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es) (cube : Fin d ≃ Cube e) :
    SignatureDrawing lab tag tables charge period phaseMoment cube
      (scaleSignature (w ^ Fintype.card M.W)
        (atomSignature cube fun l => threadedAtomPar H (outerW R O) (outerLo R O l) (outerCl R O) l)) :=
  drawing_of_map M tables tk htK htC htT htB charge chK chC chT chB tag s₀ htag period hr₁ hr₂
    phaseMoment sh w hm0 hrow htrunk hN0 cube _ fun x l => by
      rw [ofFn_four]
      have e0 : (Equiv.swap (2 : Fin 4) 3).symm 0 = 0 := by decide
      have e1 : (Equiv.swap (2 : Fin 4) 3).symm 1 = 1 := by decide
      have e2 : (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 := by decide
      have e3 : (Equiv.swap (2 : Fin 4) 3).symm 3 = 2 := by decide
      rw [e0, e1, e2, e3]
      rfl

end SymPlGH.Hardness.Sorted.Pump
